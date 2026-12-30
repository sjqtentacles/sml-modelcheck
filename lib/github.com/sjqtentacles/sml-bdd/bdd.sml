(* bdd.sml - Reduced Ordered BDDs with a hash-consing manager.

   Node ids: 0 = false terminal, 1 = true terminal, >= 2 = internal nodes.
   An internal node is a triple (var, lo, hi) with var < var(lo) and var <
   var(hi) (terminals are treated as variable numVars+1, i.e. "below" every
   real variable).  Two invariants give canonicity:

     reduced : a node with lo = hi is never created (mkNode returns lo);
     shared  : the unique table maps each distinct (var,lo,hi) to one id.

   The unique table and id counter live in mutable refs inside the manager;
   `ite` results are memoised in a per-manager computed table.  Lookups use
   association lists (no Map/HashTable in the bare basis) which is ample for
   the instances exercised here. *)

structure Bdd :> BDD =
struct
  type bdd = int
  type assignment = (int * bool) list

  exception Var of int

  type node = int * int * int   (* (var, lo, hi) *)

  type manager =
    { nvars : int,
      next  : int ref,                       (* next free id (>= 2) *)
      uniq  : (node * int) list ref,          (* (var,lo,hi) -> id   *)
      tbl   : (int * node) list ref,          (* id -> (var,lo,hi)   *)
      comp  : ((int * int * int) * int) list ref }  (* ite memo *)

  val bddTrue  = 1
  val bddFalse = 0

  fun manager n =
    if n < 0 then raise Var n
    else { nvars = n, next = ref 2, uniq = ref [], tbl = ref [], comp = ref [] }

  fun numVars ({ nvars, ... } : manager) = nvars

  (* terminals sit below every real variable *)
  fun varOf (m : manager) id =
    if id <= 1 then #nvars m + 1
    else
      let
        fun look [] = raise Var id
          | look ((k, (v, _, _)) :: rest) = if k = id then v else look rest
      in look (!(#tbl m)) end

  fun nodeOf (m : manager) id =
    let
      fun look [] = raise Var id
        | look ((k, nd) :: rest) = if k = id then nd else look rest
    in look (!(#tbl m)) end

  fun loOf m id = let val (_, lo, _) = nodeOf m id in lo end
  fun hiOf m id = let val (_, _, hi) = nodeOf m id in hi end

  fun mkNode (m : manager) (v, lo, hi) =
    if lo = hi then lo
    else
      let
        fun look [] = NONE
          | look ((k, id) :: rest) = if k = (v, lo, hi) then SOME id else look rest
      in
        case look (!(#uniq m)) of
          SOME id => id
        | NONE =>
            let val id = !(#next m)
            in #next m := id + 1;
               #uniq m := ((v, lo, hi), id) :: !(#uniq m);
               #tbl  m := (id, (v, lo, hi)) :: !(#tbl m);
               id
            end
      end

  fun mkVar (m : manager) i =
    if i < 1 orelse i > #nvars m then raise Var i
    else mkNode m (i, bddFalse, bddTrue)

  fun min3 (a, b, c) = Int.min (a, Int.min (b, c))

  fun ite (m : manager) f g h =
    if f = bddTrue then g
    else if f = bddFalse then h
    else if g = bddTrue andalso h = bddFalse then f
    else if g = h then g
    else
      let
        fun look [] = NONE
          | look ((k, r) :: rest) = if k = (f, g, h) then SOME r else look rest
      in
        case look (!(#comp m)) of
          SOME r => r
        | NONE =>
            let
              val v = min3 (varOf m f, varOf m g, varOf m h)
              fun coLo x = if varOf m x = v then loOf m x else x
              fun coHi x = if varOf m x = v then hiOf m x else x
              val lo = ite m (coLo f) (coLo g) (coLo h)
              val hi = ite m (coHi f) (coHi g) (coHi h)
              val r = mkNode m (v, lo, hi)
            in #comp m := ((f, g, h), r) :: !(#comp m); r end
      end

  fun bddNot m f       = ite m f bddFalse bddTrue
  fun bddAnd m f g     = ite m f g bddFalse
  fun bddOr  m f g     = ite m f bddTrue g
  fun bddXor m f g     = ite m f (bddNot m g) g
  fun bddImp m f g     = ite m f g bddTrue
  fun bddIff m f g     = ite m f g (bddNot m g)

  fun restrict (m : manager) f v b =
    if v < 1 orelse v > #nvars m then raise Var v
    else
    let
      fun go id =
        let val nv = varOf m id
        in if nv > v then id
           else if nv = v then (if b then hiOf m id else loOf m id)
           else mkNode m (nv, go (loOf m id), go (hiOf m id))
        end
    in go f end

  fun exists m f v = bddOr m (restrict m f v true) (restrict m f v false)
  fun forall m f v = bddAnd m (restrict m f v true) (restrict m f v false)

  (* counted in IntInf: 2^n overflows a 32-bit int from n = 31 on *)
  fun satCountInf (m : manager) f =
    let
      val n = #nvars m
      fun count (id, fromVar) : IntInf.int =
        if fromVar > n then (if id = bddTrue then 1 else 0)
        else
          let val v = varOf m id
          in if v > fromVar then 2 * count (id, fromVar + 1)
             else count (loOf m id, fromVar + 1) + count (hiOf m id, fromVar + 1)
          end
    in count (f, 1) end

  fun satCount m f = IntInf.toInt (satCountInf m f)

  (* in a reduced BDD a node denotes the constant-false function iff it IS the
     false terminal, so satisfiability of a sub-bdd is just (id <> 0). *)
  fun anySat (m : manager) f =
    if f = bddFalse then NONE
    else
      let
        val n = #nvars m
        fun go (id, level, acc) =
          if level > n then List.rev acc
          else
            let val v = varOf m id
            in if v > level then go (id, level + 1, (level, false) :: acc)
               else if loOf m id <> bddFalse
                    then go (loOf m id, level + 1, (level, false) :: acc)
                    else go (hiOf m id, level + 1, (level, true) :: acc)
            end
      in SOME (go (f, 1, [])) end

  fun isTautology f     = f = bddTrue
  fun isContradiction f = f = bddFalse
  fun equal a b         = a = b

  fun size (m : manager) f =
    let
      fun reach (id, seen) =
        if List.exists (fn x => x = id) seen then seen
        else if id <= 1 then id :: seen
        else
          let val (_, lo, hi) = nodeOf m id
          in reach (hi, reach (lo, id :: seen)) end
    in List.length (reach (f, [])) end
end
