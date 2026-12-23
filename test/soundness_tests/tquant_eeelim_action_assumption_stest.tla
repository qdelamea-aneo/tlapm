---- MODULE tquant_eeelim_action_assumption_stest ----
(* EEElim must refuse when an ASSUMPTION of the context is an action: the
   proof of the fact lives on a behavior that differs from the current one
   by stuttering steps.
   The theorem is false: take a behavior whose first step changes y.
   Then y' # y holds, and \EE x : F(x) holds (insert a step that sets x to
   1 and leaves y unchanged before the first step).
   Step <1>1 is valid and proved: F(x) implies y' = y for the first step. *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME y' # y, \EE x : F(x) PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, F(x) PROVE FALSE
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>1, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, EEElim
====
