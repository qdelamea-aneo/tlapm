---- MODULE tquant_wrapper_eeintro_eq_stest ----
(* ENABLED under two levels of INSTANCE, second form of EEIntro (witness
   given by an equation): the conclusion of the fact <1>3 has FALSE where
   the body of R!H has the ENABLED of its fairness condition.
   The theorem is false: x = TRUE forever; the flip of x is always enabled
   and never taken, whatever the hidden variable does.
   Step <1>3 is valid. *)
EXTENDS TLAPS
VARIABLE x
R == INSTANCE WrapMidT
THEOREM BadRule == (x = TRUE /\ [][FALSE]_x) => R!H
<1>1. x = TRUE => x \in BOOLEAN  OBVIOUS
<1>2. ASSUME NEW VARIABLE q
      PROVE  q = FALSE /\ (q = FALSE)' /\ [FALSE]_x => [x' = ~x /\ q' = q]_<<x, q>>
  OBVIOUS
<1>3. ASSUME NEW VARIABLE q, [](q = FALSE), x = TRUE, [][FALSE]_x
      PROVE  /\ x \in BOOLEAN
             /\ q = FALSE
             /\ [][x' = ~x /\ q' = q]_<<x, q>>
             /\ (<>[]FALSE => []<><<x' = ~x /\ q' = q>>_<<x, q>>)
  BY <1>1, <1>2, <1>3, PTL
<1> QED BY <1>3, EEIntro
====
