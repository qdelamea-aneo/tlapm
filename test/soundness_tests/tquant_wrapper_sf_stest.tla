---- MODULE tquant_wrapper_sf_stest ----
(* ENABLED under two levels of INSTANCE, strong fairness: the rule EEIntro
   must not read the ENABLED of SF in R!HS as FALSE.
   The theorem is false: x = TRUE and v = FALSE forever; the flip of x is
   always enabled and never taken. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
THEOREM BadRule == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => R!HS
<1>1. x = TRUE => x \in BOOLEAN  OBVIOUS
<1>2. [FALSE]_<<x, v>> => [x' = ~x /\ v' = v]_<<x, v>>  OBVIOUS
<1>3. ASSUME x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>> PROVE R!HS
  <2>1. x \in BOOLEAN  BY <1>1, <1>3, PTL
  <2>2. v = FALSE  BY <1>3, PTL
  <2>3. [][x' = ~x /\ v' = v]_<<x, v>>  BY <1>2, <1>3, PTL
  <2>4. []<>FALSE => []<><<x' = ~x /\ v' = v>>_<<x, v>>  BY PTL
  <2> QED BY <2>1, <2>2, <2>3, <2>4, EEIntro
<1> QED BY <1>3, PTL
====
