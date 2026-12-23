---- MODULE tquant_eeelim_action_param_stest ----
(* An ACTION parameter as an assumption is an action.  The instance
   A <- (y' # y) of this theorem is false: a behavior whose first step
   changes y satisfies \EE x : F(x) (insert a step that sets x to 1 before
   the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME NEW ACTION A, A, A => y' # y, \EE x : F(x) PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, F(x) PROVE FALSE
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>1, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, EEElim
====
