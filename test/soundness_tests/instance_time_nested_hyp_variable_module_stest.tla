---- MODULE instance_time_nested_hyp_variable_module_stest ----
(* A parametrised instance of a module that has a variable: the
   parameter replaces its constant n, and the instance is used for the
   variable y.  The theorem is false: y = 0 and x = 1 in the first
   state, then y = 1. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I(a) == INSTANCE InstTimeVar WITH n <- a, v <- x
THEOREM (y = 0) => (x = 0 \/ <>[](y = 0))
  BY I(y)!RigidN, PTL
====
sany-rejects: Level error in applying operator
