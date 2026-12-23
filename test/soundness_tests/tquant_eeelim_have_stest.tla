---- MODULE tquant_eeelim_have_stest ----
(* The action y' # y enters the context through HAVE: it is an assumption.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE y' # y => FALSE
<1>1. \EE x : F(x)  BY PTL
<1> HAVE y' # y
<1>2. ASSUME NEW VARIABLE x, F(x) PROVE FALSE
  <2>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY <1>2, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, EEElim
====
sany-rejects: Non-constant TAKE, WITNESS, or HAVE for temporal goal
