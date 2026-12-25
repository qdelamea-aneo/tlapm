---- MODULE enabledrewrites_lambda_parameter_domain_stest ----
(* As enabledrewrites_lambda_parameter_stest, for the domain of a quantifier.
   The left-hand side is ENABLED (x' = 2), that is TRUE, and the right-hand side
   is x' = 2. *)
EXTENDS TLAPS
VARIABLE x
Op(F(_)) == F(x' = 2)
THEOREM Op(LAMBDA a : ENABLED (\E i \in {a} : i)) = Op(LAMBDA a : \E i \in {a} : ENABLED i)
  BY ENABLEDrewrites
====
