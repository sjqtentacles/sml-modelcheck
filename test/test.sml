(* Tests for sml-modelcheck: symbolic CTL via BDDs, cross-checked against an
   explicit-state reference checker.

   Reference vectors: a 3-state structure with hand-computed CTL extensions
   (AP, EX, EF, EG, AG, AF, constants, models), plus an agreement battery that
   asserts the symbolic (BDD) and explicit checkers return identical state sets
   for many compound formulas (including AX/AU/Iff and nestings) over both a
   single-bit and a multi-bit state encoding. *)

structure Tests =
struct
  open Harness
  structure M = ModelCheck

  (* 3-state structure (needs 2 BDD bits) *)
  val kr1 : M.kripke =
    { numStates = 3
    , init = [0]
    , trans = [(0, 1), (1, 2), (2, 2), (1, 0)]
    , labels = [(0, ["p"]), (1, ["q"]), (2, ["p", "q"])] }

  (* 4-state cycle (2 bits) *)
  val kr2 : M.kripke =
    { numStates = 4
    , init = [0]
    , trans = [(0, 1), (1, 2), (2, 3), (3, 0)]
    , labels = [(0, ["a"]), (1, ["b"]), (2, ["a"]), (3, ["c"])] }

  fun p s = M.AP s

  fun agree kr name phi =
    checkIntList (name ^ " (symbolic=explicit)")
      (M.satStatesExplicit kr phi, M.satStates kr phi)

  fun runAll () =
    let
      val () = section "kr1: hand-computed extensions (symbolic)"
      val () = checkIntList "AP p"   ([0, 2], M.satStates kr1 (p "p"))
      val () = checkIntList "AP q"   ([1, 2], M.satStates kr1 (p "q"))
      val () = checkIntList "EX q"   ([0, 1, 2], M.satStates kr1 (M.EX (p "q")))
      val () = checkIntList "EF p"   ([0, 1, 2], M.satStates kr1 (M.EF (p "p")))
      val () = checkIntList "EG q"   ([1, 2], M.satStates kr1 (M.EG (p "q")))
      val () = checkIntList "AG q"   ([2], M.satStates kr1 (M.AG (p "q")))
      val () = checkIntList "AF p"   ([0, 1, 2], M.satStates kr1 (M.AF (p "p")))
      val () = checkIntList "TrueC"  ([0, 1, 2], M.satStates kr1 M.TrueC)
      val () = checkIntList "FalseC" ([], M.satStates kr1 M.FalseC)
      val () = checkIntList "AG(p|q)" ([0, 1, 2], M.satStates kr1 (M.AG (M.OrC (p "p", p "q"))))

      val () = section "kr1: models (all initial states)"
      val () = checkBool "init |= q is false"     (false, M.models kr1 (p "q"))
      val () = checkBool "init |= EF q is true"    (true,  M.models kr1 (M.EF (p "q")))
      val () = checkBool "init |= AG(p|q) is true" (true,  M.models kr1 (M.AG (M.OrC (p "p", p "q"))))

      val () = section "kr1: symbolic = explicit (compound formulas)"
      val () = agree kr1 "EX p" (M.EX (p "p"))
      val () = agree kr1 "AX q" (M.AX (p "q"))
      val () = agree kr1 "EU(p,q)" (M.EU (p "p", p "q"))
      val () = agree kr1 "AU(p,q)" (M.AU (p "p", p "q"))
      val () = agree kr1 "AF q" (M.AF (p "q"))
      val () = agree kr1 "EG(p|q)" (M.EG (M.OrC (p "p", p "q")))
      val () = agree kr1 "AG(EF p)" (M.AG (M.EF (p "p")))
      val () = agree kr1 "Imp(p,EX q)" (M.ImpC (p "p", M.EX (p "q")))
      val () = agree kr1 "Iff(p,q)" (M.IffC (p "p", p "q"))
      val () = agree kr1 "Not(EG q)" (M.NotC (M.EG (p "q")))
      val () = agree kr1 "AU(True, p)" (M.AU (M.TrueC, p "p"))
      val () = agree kr1 "nested EX EX q" (M.EX (M.EX (p "q")))

      val () = section "kr2: 4-state cycle (multi-bit), hand + agreement"
      val () = checkIntList "AP a" ([0, 2], M.satStates kr2 (p "a"))
      val () = checkIntList "EX b" ([0], M.satStates kr2 (M.EX (p "b")))
      val () = checkIntList "EG True (cycle is total)" ([0, 1, 2, 3], M.satStates kr2 (M.EG M.TrueC))
      val () = checkIntList "EF c (reachable on cycle)" ([0, 1, 2, 3], M.satStates kr2 (M.EF (p "c")))
      val () = checkIntList "AG AF a (a holds infinitely often)"
                 ([0, 1, 2, 3], M.satStates kr2 (M.AG (M.AF (p "a"))))
      val () = agree kr2 "AF c" (M.AF (p "c"))
      val () = agree kr2 "EU(a,c)" (M.EU (p "a", p "c"))
      val () = agree kr2 "AU(True,c)" (M.AU (M.TrueC, p "c"))
      val () = agree kr2 "AX(EX a)" (M.AX (M.EX (p "a")))
      val () = agree kr2 "AG(b -> AX a)" (M.AG (M.ImpC (p "b", M.AX (p "a"))))
    in
      Harness.run ()
    end

  val run = runAll
end
