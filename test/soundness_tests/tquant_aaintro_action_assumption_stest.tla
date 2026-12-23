---- MODULE tquant_aaintro_action_assumption_stest ----
(* AAIntro must refuse when an assumption of the context is an action.
   The theorem is false: on a behavior whose first step changes y,
   \EE x : F(x) holds (insert a step that sets x to 1 before the first
   step), so \AA x : ~F(x) does not.
   The fact <1>1 is valid and proved: F(x) implies y' = y. *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM ASSUME y' # y PROVE \AA x : ~F(x)
<1>1. ASSUME NEW VARIABLE x PROVE ~F(x)
  <2>1. ASSUME F(x) PROVE FALSE
    <3>1. x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
      BY <2>1, PTL DEF F
    <3>2. 0 # 1  OBVIOUS
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, AAIntro
====
