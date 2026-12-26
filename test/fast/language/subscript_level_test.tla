---- MODULE subscript_level_test ----
(* The subscript of an action must be a state function. *)
EXTENDS TLAPS
VARIABLE x
THEOREM [x' = 1]_(x') => TRUE
  OBVIOUS
====
result: 3
stderr: Level error: the argument of the subscript of an action has level 2
nostderr: status:proved
sany-rejects: Level error
