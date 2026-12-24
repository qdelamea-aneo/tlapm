---- MODULE tquant_wrapper_nested_minimal_stest ----
(* ENABLED under two levels of INSTANCE, smallest case for the rules:
   WrapFairMidT extends TLAPS and contains I == INSTANCE WrapFairInner.
   The rule EEIntro must not read the ENABLED of R!I!Fair as FALSE.
   The theorem is false: x = TRUE forever (the flip is always enabled and
   never taken, so that WF_x(x' = ~x) is false). *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapFairMidT
THEOREM Bad2 == \EE p : [](p = p) /\ R!I!Fair
<1>1. <>[]FALSE => []<><<x' = ~x>>_x BY PTL
<1>2. [](v = v)
  <2>1. v = v OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, <1>2, EEIntro
====
