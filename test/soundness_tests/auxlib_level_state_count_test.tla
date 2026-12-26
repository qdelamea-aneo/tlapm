---- MODULE auxlib_level_state_count_test ----
(* The number of steps depends on y, a variable that is not in the tuple x.
   The theorem is false: a step that changes x and y gives the count -1. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

S == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 0,
                                 Count     <- LAMBDA u, w : IF y' = y THEN 0 ELSE -1
THEOREM \EE s : S!After(x, s)
BY S!AfterExists, AAElim
====
result: 3
stderr: Level error in instantiating module 'AuxStuttering': .* substituted for 'Count' is 2
sany-rejects: Level error in instantiating module
