---- MODULE tquant_eeintro_action_param_stest ----
(* R1 finding 1(b): the body of the quantifier mentions an ACTION
   parameter.  An instance of the parameter can mention the witness
   variable: with A <- (v' = w') the assumption is ~ENABLED (v' # w' /\
   v' = w'), which is true, and the conclusion is
   \EE x : ~ENABLED (x' # w' /\ v' = w'), which is false for every behavior.
   The theorem is false for this instance. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM ASSUME NEW ACTION A, ~ ENABLED (v' # w' /\ A)
        PROVE  \EE x : ~ ENABLED (x' # w' /\ A)
BY EEIntro
====
