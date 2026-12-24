---- MODULE tquant_eeelim_curried_action_antecedent_stest ----
(* The goal is A => (B => FALSE): both A and B are antecedents, and B is
   an action.  EEElim must refuse it as it refuses A /\ B => FALSE.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step),
   y = y and y' # y. *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE (y = y) => (y' # y => FALSE)
<1>1. ASSUME NEW VARIABLE x, F(x), y' # y PROVE FALSE
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>1, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>1, EEElim
====
