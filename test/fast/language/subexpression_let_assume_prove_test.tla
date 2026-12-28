---- MODULE subexpression_let_assume_prove_test ----
(* Parts of theorems and proof steps with a LET: their h is that of the LET. *)
EXTENDS TLAPS
THEOREM T1 == ASSUME LET h == 1 IN h = 2, TRUE PROVE FALSE
  OBVIOUS
THEOREM T2 == ASSUME lab :: ASSUME TRUE PROVE LET h == 1 IN h = 2
              PROVE LET h(y) == y IN \A z \in {1} : h(z) = 2
  OBVIOUS
THEOREM T3 == ASSUME TRUE PROVE LET k == LET h == 1 IN h IN k = 2 \/ TRUE
<1>1. ASSUME TRUE PROVE LET h == 3 IN h = 2 \/ TRUE
  <2>1. <1>1!2!1!1 = FALSE
    OBVIOUS
  <2>2. QED
    OBVIOUS
<1>2. T3!2!1!1 = FALSE
  OBVIOUS
<1>3. DEFINE g == LET h == 5 IN h = 2
<1>4. g!1 = FALSE
  OBVIOUS
<1>5. QED
  OBVIOUS

h == 2
R1 == T1!1!1
R2 == T2!lab!2!1
R3 == T2!2!1!(1)
R4 == T3!2!1!1
THEOREM R1 = FALSE
  BY DEF R1, h
THEOREM R2 = FALSE
  BY DEF R2, h
THEOREM R3 = FALSE
  BY DEF R3, h
THEOREM R4 = FALSE
  BY DEF R4, h
====
nostderr: status:failed
