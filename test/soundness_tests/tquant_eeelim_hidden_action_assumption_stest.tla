---- MODULE tquant_eeelim_hidden_action_assumption_stest ----
(* As tquant_eeelim_action_assumption_stest, but the action-level assumption
   is a HIDDEN hypothesis of the obligation of EEElim (assumption of the
   enclosing named step <1>1, not cited).
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE y' = y
<1>1. ASSUME y' # y PROVE FALSE
  <2>1. ASSUME NEW VARIABLE x, F(x) PROVE FALSE
    <3>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
      BY <2>1, PTL DEF F
    <3>2. 0 # 1  OBVIOUS
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. \EE x : F(x)  BY PTL
  <2> QED BY <2>1, <2>2, EEElim
<1> QED BY <1>1
====
