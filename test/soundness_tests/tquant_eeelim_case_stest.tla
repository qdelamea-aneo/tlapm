---- MODULE tquant_eeelim_case_stest ----
(* The action y' # y enters the context through CASE: it is an assumption.
   The theorem is false: a behavior whose first step changes y satisfies
   \EE x : F(x) (insert a step that sets x to 1 before the first step). *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME \EE x : F(x) PROVE y' = y
<1>1. CASE y' # y
  <2>1. ASSUME NEW VARIABLE x, F(x) PROVE FALSE
    <3>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
      BY <2>1, PTL DEF F
    <3>2. 0 # 1  OBVIOUS
    <3> QED BY <1>1, <3>1, <3>2
  <2>2. \EE x : F(x)  BY PTL
  <2>3. FALSE  BY <2>1, <2>2, EEElim
  <2> QED BY <2>3
<1>2. CASE y' = y  BY <1>2
<1> QED BY <1>1, <1>2
====
sany-rejects: Non-constant CASE for temporal goal
