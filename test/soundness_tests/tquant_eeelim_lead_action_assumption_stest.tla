---- MODULE tquant_eeelim_lead_action_assumption_stest ----
(* As tquant_eeelim_lead_action_antecedent_stest, with the action y' # y
   as an assumption of the theorem: the leading hypothesis of the fact
   <1>1 is then a usable fact, but an assumption that is not invariant
   under stuttering.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME y' # y PROVE (\EE x : F(x)) => FALSE
<1>1. ASSUME y' # y, NEW VARIABLE x, F(x) PROVE FALSE
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>1, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>1, EEElim
====
