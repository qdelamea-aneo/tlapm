---- MODULE tquant_aaintro_action_antecedent_stest ----
(* AAIntro must refuse a goal A => \AA x : F whose antecedent A is an
   action: A is used on behaviors that differ from the current one by
   stuttering steps.
   The theorem is false: on a behavior whose first step changes y,
   \EE x : F(x) holds (insert a step that sets x to 1 before the first
   step), so \AA x : ~F(x) does not. *)
EXTENDS TLAPS
VARIABLE y
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>

THEOREM y' # y => \AA x : ~F(x)
<1>1. ASSUME NEW VARIABLE x PROVE y' # y => ~F(x)
  <2>1. F(x) => x = 0 /\ [(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
    BY PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, AAIntro
====
sany-rejects: has both temporal formula and action as arguments
