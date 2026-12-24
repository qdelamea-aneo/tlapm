---- MODULE tquant_wrapper_eeelim_cdot_assumption_stest ----
(* \cdot under two levels of INSTANCE, in an assumption of the context of
   EEElim.  R!I(v)!Chg is (x' = x /\ v' = v) \cdot (v' # v), that is
   v' # v: an action, which EEElim must refuse in its context (the rule
   used to take the definition R!CdotWrapper, FALSE, for it).
   The theorem is false: take a behavior whose first step changes v.
   \EE h : F(h) holds of it (insert a step that sets h to 1 and leaves v
   unchanged before the first step).
   Steps <1>1 and <1>2 are valid: F(h) implies v' = v for the first step. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
F(h) == h = 0 /\ [][(h = 0 /\ h' = 1 /\ v' = v) \/ (h = 1 /\ h' = 0)]_<<h, v>>
THEOREM ASSUME R!I(v)!Chg, \EE h : F(h) PROVE FALSE
<1>1. R!I(v)!Chg => v' # v
  BY ExpandCdot DEF R!I!Chg, R!I!Idle
<1>2. ASSUME NEW VARIABLE h, F(h) PROVE FALSE
  <2>1. h = 0 /\ [(h = 0 /\ h' = 1 /\ v' = v) \/ (h = 1 /\ h' = 0)]_<<h, v>>
    BY <1>2, PTL DEF F
  <2>2. 0 # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>2, EEElim
====
