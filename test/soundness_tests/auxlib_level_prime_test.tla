---- MODULE auxlib_level_prime_test ----
(* The operator Update of AuxHistory is replaced by one that primes its
   argument: the new value of h would depend on h'.  The theorem is false if
   x changes: h' = IF h' = 0 THEN 1 ELSE 0 has no solution. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : 0,
       Update <- LAMBDA u, w, h : IF h' = 0 THEN 1 ELSE 0
THEOREM \EE h : H!History(x, h)
BY H!HistoryExists, AAElim
====
result: 3
stderr: Level error in instantiating module 'AuxHistory': .* substituted for 'Update' is 2
sany-rejects: Level error in instantiating module
