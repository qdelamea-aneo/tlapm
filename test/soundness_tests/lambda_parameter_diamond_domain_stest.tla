---- MODULE lambda_parameter_diamond_domain_stest ----
(* As lambda_parameter_box_domain_stest, for <> and \E.  The theorem is false
   for x = {} now and x = {1}, y = 1 later. *)
EXTENDS TLAPS
VARIABLES x, y
Op(F(_)) == F(x)
THEOREM Op(LAMBDA s : <>(\E i \in s : i = y)) <=> Op(LAMBDA s : \E i \in s : <>(i = y))
  OBVIOUS
====
