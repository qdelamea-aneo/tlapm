---- MODULE auxlib_level_let_test ----
(* As auxlib_level_prime_test, the prime being hidden in a LET and in a
   definition. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

Nxt(a) == a'
Up(u, w, h) == LET k == Nxt(h) IN IF k = 0 THEN 1 ELSE 0
H == INSTANCE AuxHistory WITH Init <- LAMBDA u : 0, Update <- Up
THEOREM \EE h : H!History(x, h)
BY H!HistoryExists, AAElim
====
result: 3
stderr: Level error in instantiating module 'AuxHistory': .* substituted for 'Update' is 2
sany-rejects: Level error in instantiating module
