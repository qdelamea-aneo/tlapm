---- MODULE tquant_eeelim_lead_action_antecedent_stest ----
(* The fact <1>1 has the action y' # y in front of the declaration of its
   variable.  That hypothesis is available as an antecedent of the goal,
   but it is an action: it holds for the current behavior and not for the
   behavior, with additional stuttering steps, in which F(x) holds.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE y' # y => FALSE
<1>1. ASSUME y' # y, NEW VARIABLE x, F(x) PROVE FALSE
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>1, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>1, EEElim
====
