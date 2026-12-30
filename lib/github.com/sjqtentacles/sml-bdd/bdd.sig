(* bdd.sig

   Reduced Ordered Binary Decision Diagrams (ROBDDs) in pure Standard ML.

   A `manager` owns a unique table (hash-consing): every structurally distinct
   (variable, low, high) triple is allocated at most one integer node id, and
   redundant nodes (low = high) are never created.  Consequently the
   representation is *canonical*: two BDDs denote the same Boolean function iff
   they are the very same node id, so `equal` is just id equality, `bddTrue`
   is the constant `1` node and `bddFalse` the constant `0` node.

   Variables are named by positive ints `1..n`, fixed when the manager is
   created, and ordered by that index (smaller index = nearer the root).  A
   node `(v, lo, hi)` branches to `lo` when variable `v` is false and `hi` when
   it is true.

   The manager is internally mutable (the unique table grows as nodes are
   built) but the interface is deterministic and free of FFI, threads, clocks
   and randomness: the same calls produce the same node ids under MLton and
   Poly/ML. *)

signature BDD =
sig
  type bdd = int               (* an interned node id within a manager *)
  type manager
  type assignment = (int * bool) list

  exception Var of int         (* variable index out of 1..numVars *)

  (* create a manager over variables 1..n *)
  val manager   : int -> manager
  val numVars   : manager -> int

  (* terminals (manager-independent canonical ids) *)
  val bddTrue   : bdd
  val bddFalse  : bdd

  (* the projection function for variable i (1-based) *)
  val mkVar     : manager -> int -> bdd

  (* Boolean connectives *)
  val bddNot    : manager -> bdd -> bdd
  val bddAnd    : manager -> bdd -> bdd -> bdd
  val bddOr     : manager -> bdd -> bdd -> bdd
  val bddXor    : manager -> bdd -> bdd -> bdd
  val bddImp    : manager -> bdd -> bdd -> bdd
  val bddIff    : manager -> bdd -> bdd -> bdd

  (* if-then-else: ite f g h = (f AND g) OR (NOT f AND h) *)
  val ite       : manager -> bdd -> bdd -> bdd -> bdd

  (* restrict, exists and forall raise Var v if v is out of 1..numVars. *)
  (* cofactor: fix variable v to b *)
  val restrict  : manager -> bdd -> int -> bool -> bdd
  (* existential quantification over variable v *)
  val exists    : manager -> bdd -> int -> bdd
  (* universal quantification over variable v *)
  val forall    : manager -> bdd -> int -> bdd

  (* number of satisfying assignments over all numVars variables; satCount
     raises Overflow if that number does not fit in an int (possible from 31
     variables on with MLton's 32-bit int), satCountInf never does *)
  val satCount    : manager -> bdd -> int
  val satCountInf : manager -> bdd -> IntInf.int
  (* some satisfying assignment (complete over 1..numVars), or NONE *)
  val anySat    : manager -> bdd -> assignment option

  (* canonical predicates *)
  val isTautology     : bdd -> bool   (* = bddTrue  *)
  val isContradiction : bdd -> bool   (* = bddFalse *)
  val equal           : bdd -> bdd -> bool

  (* number of distinct nodes reachable from a bdd (terminals included) *)
  val size      : manager -> bdd -> int
end
