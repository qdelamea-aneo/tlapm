---- MODULE lambda_parameter_box_domain_stest ----
(* The parameter s of the LAMBDA stands for x.  The left-hand side reads x in
   every state, and the right-hand side only in the first one.  The theorem is
   false for x = {} now and x = {1}, y = 1 later. *)
EXTENDS TLAPS
VARIABLES x, y
Op(F(_)) == F(x)
THEOREM Op(LAMBDA s : [](\A i \in s : i # y)) <=> Op(LAMBDA s : \A i \in s : [](i # y))
  OBVIOUS
====
