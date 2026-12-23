---- MODULE tquant_eeelim_take_stest ----
(* TAKE c \in {y'} declares a constant whose domain is an action-level
   expression: an assumption about the first step.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step),
   and then c = y fails for c = y'. *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE \A c \in {y'} : c = y
<1> TAKE c \in {y'}
<1>2. ASSUME NEW VARIABLE x, F(x) PROVE c = y
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>2, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <2>1, <2>2
<1>3. \EE x : F(x)  BY PTL
<1> QED BY <1>2, <1>3, EEElim
====
sany-rejects: Non-constant TAKE, WITNESS, or HAVE for temporal goal
