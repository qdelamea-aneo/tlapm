---- MODULE tquant_eeelim_negated_action_stest ----
(* The goal ~A is read as A => FALSE: A is an antecedent, and here it is
   an action.  EEElim must refuse it.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE ~(y' # y)
<1>1. ASSUME NEW VARIABLE x, F(x) PROVE ~(y' # y)
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>1, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, EEElim
====
