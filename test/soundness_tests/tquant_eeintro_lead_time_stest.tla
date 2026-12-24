---- MODULE tquant_eeintro_lead_time_stest ----
(* The leading hypothesis y = 0 of the fact <2>1 is an assumption that is
   known for the first state only.  The rule step <2>2 is legitimate (its
   result holds for the current behavior); the false theorem needs that
   result at all later times, and the step <2>3 by PTL must fail.
   The theorem is false: y = 0, 1, 1, 1, ...  From the second state on no
   x is always 0 and equal to y. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (y = 0) => [](\EE x : [](x = 0) /\ x = y)
<1>1. ASSUME y = 0 PROVE [](\EE x : [](x = 0) /\ x = y)
  <2>1. ASSUME y = 0, NEW VARIABLE x, [](x = 0) PROVE [](x = 0) /\ x = y
    <3>1. x = 0 /\ y = 0 => x = y  OBVIOUS
    <3> QED BY <2>1, <3>1, PTL
  <2>2. \EE x : [](x = 0) /\ x = y
    BY <1>1, <2>1, EEIntro
  <2>3. [](\EE x : [](x = 0) /\ x = y)
    BY <2>2, PTL
  <2> QED BY <2>3
<1> QED BY <1>1
====
