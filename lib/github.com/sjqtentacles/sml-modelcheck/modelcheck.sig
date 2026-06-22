(* modelcheck.sig

   Symbolic CTL model checking over finite Kripke structures, in pure Standard
   ML.  Sets of states and the transition relation are represented as reduced
   ordered binary decision diagrams using the vendored `sml-bdd` library: states
   are encoded in `k` Boolean present-state variables, the transition relation
   in present+next variables, and the temporal operators are computed by BDD
   pre-image (`EX`) and least/greatest fixpoints (`EU`, `EG`).

   A Kripke structure is given explicitly: a state count, the initial states,
   the transition relation as (from, to) pairs, and an atomic-proposition
   labelling.  The transition relation is assumed total (every state has a
   successor), as usual for CTL.

   `satStates` returns the (sorted) states satisfying a formula via the BDD
   engine; `satStatesExplicit` is an independent explicit-state reference
   checker over integer sets, useful for cross-validation.  Both are
   deterministic and agree.

   No FFI, threads, clock or randomness: byte-identical under MLton and
   Poly/ML. *)

signature MODELCHECK =
sig
  datatype ctl =
      AP of string
    | TrueC
    | FalseC
    | NotC of ctl
    | AndC of ctl * ctl
    | OrC  of ctl * ctl
    | ImpC of ctl * ctl
    | IffC of ctl * ctl
    | EX of ctl              (* exists next *)
    | EF of ctl              (* exists finally *)
    | EG of ctl              (* exists globally *)
    | AX of ctl              (* all next *)
    | AF of ctl              (* all finally *)
    | AG of ctl              (* all globally *)
    | EU of ctl * ctl        (* exists [a U b] *)
    | AU of ctl * ctl        (* all [a U b] *)

  type kripke = {
    numStates : int,
    init      : int list,
    trans     : (int * int) list,
    labels    : (int * string list) list
  }

  exception Model of string

  (* states (sorted, 0-based) satisfying the formula, computed symbolically *)
  val satStates : kripke -> ctl -> int list

  (* the structure models the formula iff every initial state satisfies it *)
  val models : kripke -> ctl -> bool

  (* independent explicit-state reference checker (integer set fixpoints) *)
  val satStatesExplicit : kripke -> ctl -> int list
end
