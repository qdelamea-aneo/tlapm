---- MODULE auxlib_level_state_set_test ----
(* The set of predictions {y} is not a constant.  The theorem is false if
   x is always the previous value of y and y takes three values: p is chosen
   among the values that y had one step too early. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

P == INSTANCE AuxProphecy WITH Values <- {y},
                               Uses   <- LAMBDA u, w : TRUE,
                               Good   <- LAMBDA i, u, w : w = i
THEOREM P!Possible(x) => \EE p : P!Prophecy(x, p)
BY P!ProphecyExists, AAElim
====
result: 3
stderr: Level error in instantiating module 'AuxProphecy': .* substituted for 'Values' is 1
sany-rejects: Level error in instantiating module
