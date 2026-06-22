(* demo.sml - symbolic CTL model checking of a tiny 3-state traffic light.
   Deterministic: identical output on every run and both compilers. *)

structure M = ModelCheck

(* states: 0 = red, 1 = green, 2 = yellow; cycle red -> green -> yellow -> red *)
val light : M.kripke =
  { numStates = 3
  , init = [0]
  , trans = [(0, 1), (1, 2), (2, 0)]
  , labels = [(0, ["red"]), (1, ["green"]), (2, ["yellow"])] }

fun p s = M.AP s
fun showSet xs = "{" ^ String.concatWith "," (List.map Int.toString xs) ^ "}"
fun row name phi =
  print ("  " ^ StringCvt.padRight #" " 22 name ^ " sat = "
         ^ showSet (M.satStates light phi)
         ^ "   models = " ^ Bool.toString (M.models light phi) ^ "\n")

val () = print "Traffic light (0=red -> 1=green -> 2=yellow -> 0), checked symbolically:\n\n"
val () = row "red" (p "red")
val () = row "EX green" (M.EX (p "green"))
val () = row "EF yellow" (M.EF (p "yellow"))
val () = row "AG EF red" (M.AG (M.EF (p "red")))
val () = row "AG (green -> AX yellow)" (M.AG (M.ImpC (p "green", M.AX (p "yellow"))))
val () = row "AG !(green & red)" (M.AG (M.NotC (M.AndC (p "green", p "red"))))
val () = print "\n  (AG EF red: red is always reachable; the safety/liveness props hold.)\n"
