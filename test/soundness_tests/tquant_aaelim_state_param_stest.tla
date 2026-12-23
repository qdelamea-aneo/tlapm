---- MODULE tquant_aaelim_state_param_stest ----
(* The body of the \AA formula mentions a STATE parameter s.  With the
   instance s <- v the assumption is \AA x : ENABLED (x' # v'), which is
   true, and the conclusion is ENABLED (v' # v'), which is false for every
   behavior.  The theorem is false for this instance. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM ASSUME NEW STATE s, \AA x : ENABLED (x' # s')
        PROVE  ENABLED (v' # s')
BY AAElim
====
