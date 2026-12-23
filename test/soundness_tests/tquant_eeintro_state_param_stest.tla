---- MODULE tquant_eeintro_state_param_stest ----
(* The body of the quantifier mentions a STATE parameter s.  With the
   instance s <- v the assumption is ~ENABLED (v' # v'), which is true, and
   the conclusion is \EE x : ~ENABLED (x' # v'), which is false for every
   behavior.  The theorem is false for this instance. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM ASSUME NEW STATE s, ~ ENABLED (v' # s')
        PROVE  \EE x : ~ ENABLED (x' # s')
BY EEIntro
====
