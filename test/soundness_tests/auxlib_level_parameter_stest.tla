---- MODULE auxlib_level_parameter_stest ----
(* An instance with a parameter z, which is then replaced by the variable y.
   The set of predictions {y} is not a constant, and the theorem is false (see
   auxlib_level_state_set_test).  tlapm's parser accepts P(y); the theorems of
   an instance with parameters must then not be usable. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

P(z) == INSTANCE AuxProphecy WITH Values <- {z},
                                  Uses   <- LAMBDA u, w : TRUE,
                                  Good   <- LAMBDA i, u, w : w = i
THEOREM P(y)!Possible(x) => \EE p : P(y)!Prophecy(x, p)
BY P(y)!ProphecyExists, AAElim
====
sany-rejects: Level error in applying operator P!Possible
