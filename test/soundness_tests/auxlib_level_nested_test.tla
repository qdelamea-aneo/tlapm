---- MODULE auxlib_level_nested_test ----
(* The operator that primes its argument is given to a module that gives it
   to AuxHistory. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

---- MODULE Mid ----
CONSTANT Op(_)
H == INSTANCE AuxHistory WITH Init <- LAMBDA u : 0, Update <- LAMBDA u, w, h : Op(h)
====
M == INSTANCE Mid WITH Op <- LAMBDA h : IF h' = 0 THEN 1 ELSE 0
THEOREM \EE h : M!H!History(x, h)
BY M!H!HistoryExists, AAElim
====
result: 3
stderr: Level error in instantiating module 'Mid': .* substituted for 'Op' is 2
sany-rejects: Level error in instantiating module
