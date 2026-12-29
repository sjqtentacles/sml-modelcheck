(* modelcheck.sml - implementation of the MODELCHECK signature. *)

structure ModelCheck :> MODELCHECK =
struct
  structure B = Bdd

  datatype ctl =
      AP of string
    | TrueC
    | FalseC
    | NotC of ctl
    | AndC of ctl * ctl
    | OrC  of ctl * ctl
    | ImpC of ctl * ctl
    | IffC of ctl * ctl
    | EX of ctl
    | EF of ctl
    | EG of ctl
    | AX of ctl
    | AF of ctl
    | AG of ctl
    | EU of ctl * ctl
    | AU of ctl * ctl

  type kripke = {
    numStates : int,
    init      : int list,
    trans     : (int * int) list,
    labels    : (int * string list) list
  }

  exception Model of string

  (* sorted, unique int-list set operations *)
  fun insI (x, []) = [x]
    | insI (x, y :: ys) =
        if x < y then x :: y :: ys
        else if x = y then y :: ys
        else y :: insI (x, ys)
  fun mkSet xs = List.foldl insI [] xs
  fun memI x xs = List.exists (fn y => y = x) xs
  fun unionI (xs, ys) = List.foldl insI ys xs
  fun interI (xs, ys) = List.filter (fn x => memI x ys) xs
  fun diffI (xs, ys) = List.filter (fn x => not (memI x ys)) xs
  fun eqSet (xs, ys) = xs = ys     (* both kept sorted/unique *)

  fun pow2 b = if b <= 0 then 1 else 2 * pow2 (b - 1)
  fun bitsFor n =
    let fun go b = if pow2 b >= n then b else go (b + 1)
    in if n <= 1 then 1 else Int.max (1, go 0) end

  fun statesOf (kr : kripke) = List.tabulate (#numStates kr, fn i => i)
  (* a state may have several entries; all of them count *)
  fun labelOf (kr : kripke) s =
    List.concat (List.mapPartial (fn (t, ls) => if t = s then SOME ls else NONE) (#labels kr))

  (* the states below `size` (>= 0) that have no successor, in order *)
  fun deadlocksBelow size (kr : kripke) =
    let
      val hasSucc = Array.array (size, false)
      val () = List.app (fn (s, _) => if s >= 0 andalso s < size
                                      then Array.update (hasSucc, s, true) else ())
                        (#trans kr)
    in
      Array.foldri (fn (s, b, acc) => if b then acc else s :: acc) [] hasSucc
    end

  (* Every state id must name a state and every state must have a successor:
     otherwise the two engines disagree, or give answers that are wrong for
     CTL, whose semantics needs infinite paths. *)
  fun validate (kr : kripke) =
    let
      val n = #numStates kr
      val () = if n <= 0 then raise Model "numStates must be positive" else ()
      fun state what s =
        if s >= 0 andalso s < n then ()
        else raise Model (what ^ ": no such state: " ^ Int.toString s)
      val () = List.app (state "init") (#init kr)
      val () = List.app (fn (s, t) => (state "trans" s; state "trans" t)) (#trans kr)
      val () = List.app (fn (s, _) => state "labels" s) (#labels kr)
    in
      (* m transitions have at most m sources, so if any state is a dead end,
         one of states 0..m is: a huge numStates needs no huge array *)
      case deadlocksBelow (Int.min (n, List.length (#trans kr) + 1)) kr of
          [] => ()
        | s :: _ => raise Model ("state has no successor: " ^ Int.toString s)
    end

  fun totalize (kr as { numStates, init, trans, labels } : kripke) : kripke =
    if numStates <= 0 then kr
    else { numStates = numStates, init = init, labels = labels
         , trans = trans @ List.map (fn s => (s, s)) (deadlocksBelow numStates kr) }

  (* ---------------- symbolic (BDD) checker ---------------- *)

  fun satStates (kr : kripke) phi =
    let
      val () = validate kr
      val k = bitsFor (#numStates kr)
      val mgr = B.manager (2 * k)
      (* present var for bit j (0-based) is j+1; next var is k+j+1 *)
      fun bit s j = Int.mod (Int.div (s, pow2 j), 2) = 1
      fun litPres j b = if b then B.mkVar mgr (j + 1) else B.bddNot mgr (B.mkVar mgr (j + 1))
      fun litNext j b = if b then B.mkVar mgr (k + j + 1) else B.bddNot mgr (B.mkVar mgr (k + j + 1))
      fun statePres s =
        List.foldl (fn (j, acc) => B.bddAnd mgr acc (litPres j (bit s j))) B.bddTrue
          (List.tabulate (k, fn j => j))
      fun stateNext s =
        List.foldl (fn (j, acc) => B.bddAnd mgr acc (litNext j (bit s j))) B.bddTrue
          (List.tabulate (k, fn j => j))
      val orL = List.foldl (fn (b, acc) => B.bddOr mgr acc b) B.bddFalse
      (* atomic proposition: disjunction of present-encodings of labelled states *)
      fun apBdd p =
        orL (List.map statePres (List.filter (fn s => memI p (labelOf kr s)) (statesOf kr)))
      (* transition relation over present+next *)
      val transBdd =
        orL (List.map (fn (s, t) => B.bddAnd mgr (statePres s) (stateNext t)) (#trans kr))
      (* rename all present vars to next vars in f *)
      fun renameP2N f =
        List.foldl
          (fn (j, acc) =>
             B.ite mgr (B.mkVar mgr (k + j + 1))
                       (B.restrict mgr acc (j + 1) true)
                       (B.restrict mgr acc (j + 1) false))
          f (List.tabulate (k, fn j => j))
      (* EX: pre-image.  f over present -> states with a successor in f *)
      fun expre f =
        let
          val fn' = renameP2N f
          val conj = B.bddAnd mgr transBdd fn'
        in
          List.foldl (fn (j, acc) => B.exists mgr acc (k + j + 1)) conj
            (List.tabulate (k, fn j => j))
        end
      (* least fixpoint for EU(a,b): mu Z. b | (a & EX Z) *)
      fun eu fa fb =
        let
          fun iter z =
            let val z' = B.bddOr mgr fb (B.bddAnd mgr fa (expre z))
            in if B.equal z' z then z else iter z' end
        in iter B.bddFalse end
      (* greatest fixpoint for EG(a): nu Z. a & EX Z *)
      fun eg fa =
        let
          fun iter z =
            let val z' = B.bddAnd mgr fa (expre z)
            in if B.equal z' z then z else iter z' end
        in iter B.bddTrue end
      fun ef fb = eu B.bddTrue fb
      fun ev (AP p) = apBdd p
        | ev TrueC = B.bddTrue
        | ev FalseC = B.bddFalse
        | ev (NotC a) = B.bddNot mgr (ev a)
        | ev (AndC (a, b)) = B.bddAnd mgr (ev a) (ev b)
        | ev (OrC (a, b)) = B.bddOr mgr (ev a) (ev b)
        | ev (ImpC (a, b)) = B.bddImp mgr (ev a) (ev b)
        | ev (IffC (a, b)) = B.bddIff mgr (ev a) (ev b)
        | ev (EX a) = expre (ev a)
        | ev (EF a) = ef (ev a)
        | ev (EG a) = eg (ev a)
        | ev (AX a) = B.bddNot mgr (expre (B.bddNot mgr (ev a)))
        | ev (AF a) = B.bddNot mgr (eg (B.bddNot mgr (ev a)))
        | ev (AG a) = B.bddNot mgr (ef (B.bddNot mgr (ev a)))
        | ev (EU (a, b)) = eu (ev a) (ev b)
        | ev (AU (a, b)) =
            (* A[a U b] = !(E[!b U (!a & !b)] | EG !b) *)
            let val na = B.bddNot mgr (ev a) and nb = B.bddNot mgr (ev b)
            in B.bddNot mgr (B.bddOr mgr (eu nb (B.bddAnd mgr na nb)) (eg nb)) end
      val result = ev phi
    in
      List.filter
        (fn s => not (B.equal (B.bddAnd mgr result (statePres s)) B.bddFalse))
        (statesOf kr)
    end

  fun models kr phi =
    let val sat = satStates kr phi
    in List.all (fn s => memI s sat) (#init kr) end

  (* ---------------- explicit-state reference checker ---------------- *)

  fun satStatesExplicit (kr : kripke) phi =
    let
      val () = validate kr
      val all = statesOf kr
      fun apSet p = List.filter (fn s => memI p (labelOf kr s)) all
      (* pre-image: states with a successor in T *)
      fun pre tset = mkSet (List.map #1 (List.filter (fn (_, t) => memI t tset) (#trans kr)))
      fun eu fa fb =
        let
          fun iter z =
            let val z' = unionI (fb, interI (fa, pre z))
            in if eqSet (z', z) then z else iter z' end
        in iter [] end
      fun eg fa =
        let
          fun iter z =
            let val z' = interI (fa, pre z)
            in if eqSet (z', z) then z else iter z' end
        in iter all end
      fun ef fb = eu all fb
      fun ev (AP p) = apSet p
        | ev TrueC = all
        | ev FalseC = []
        | ev (NotC a) = diffI (all, ev a)
        | ev (AndC (a, b)) = interI (ev a, ev b)
        | ev (OrC (a, b)) = unionI (ev a, ev b)
        | ev (ImpC (a, b)) = unionI (diffI (all, ev a), ev b)
        | ev (IffC (a, b)) =
            let val sa = ev a and sb = ev b
            in unionI (interI (sa, sb), interI (diffI (all, sa), diffI (all, sb))) end
        | ev (EX a) = pre (ev a)
        | ev (EF a) = ef (ev a)
        | ev (EG a) = eg (ev a)
        | ev (AX a) = diffI (all, pre (diffI (all, ev a)))
        | ev (AF a) = diffI (all, eg (diffI (all, ev a)))
        | ev (AG a) = diffI (all, ef (diffI (all, ev a)))
        | ev (EU (a, b)) = eu (ev a) (ev b)
        | ev (AU (a, b)) =
            let val na = diffI (all, ev a) and nb = diffI (all, ev b)
            in diffI (all, unionI (eu nb (interI (na, nb)), eg nb)) end
    in
      ev phi
    end
end
