---- MODULE tquant_eeelim_pick_stest ----
(* PICK c : c = y' puts the action-level formula c = y' in the context as
   an assumption (c is then the value of y after the first step).
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE y' = y
<1>1. PICK c : c = y'  OBVIOUS
<1>2. ASSUME NEW VARIABLE x, F(x) PROVE c = y
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>2, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2
<1>3. \EE x : F(x)  BY PTL
<1>4. c = y  BY <1>2, <1>3, EEElim
<1> QED BY <1>1, <1>4
====
