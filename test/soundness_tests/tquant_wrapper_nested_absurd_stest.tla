---- MODULE tquant_wrapper_nested_absurd_stest ----
(* ENABLED under two levels of INSTANCE.  WrapMidT extends TLAPS and
   contains I(q) == INSTANCE WrapInner, whose Fair has a WF condition; it
   is instantiated here.  The ENABLED of that WF must stay ENABLED: it
   used to become a reference to the definition R!EnabledWrapper, a copy
   of a dummy definition (FALSE) of the module TLAPS, which the rules
   unfolded (BadRule) and which DEF expanded (BadPTL).  Weak fairness was
   then trivially true.

   All three theorems are false.  Counter-model: x = TRUE and v = FALSE
   forever.  It satisfies the hypothesis; R!H is false of it, because the
   flip of x is always enabled and never taken.  R!Live is a correct
   theorem of WrapMidT.

   Step <2>4 of BadRule is valid; the step refused is the EEIntro step:
   its fact <2>4 is not the fairness conjunct of the goal. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
(* A. through the rule EEIntro *)
THEOREM BadRule == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => R!H
<1>1. x = TRUE => x \in BOOLEAN  OBVIOUS
<1>2. [FALSE]_<<x, v>> => [x' = ~x /\ v' = v]_<<x, v>>  OBVIOUS
<1>3. ASSUME x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>> PROVE R!H
  <2>1. x \in BOOLEAN  BY <1>1, <1>3, PTL
  <2>2. v = FALSE  BY <1>3, PTL
  <2>3. [][x' = ~x /\ v' = v]_<<x, v>>  BY <1>2, <1>3, PTL
  <2>4. <>[]FALSE => []<><<x' = ~x /\ v' = v>>_<<x, v>>  BY PTL
  <2> QED BY <2>1, <2>2, <2>3, <2>4, EEIntro
<1> QED BY <1>3, PTL
(* B. without any \EE rule: backends only *)
THEOREM BadPTL == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => R!I(v)!Fair
<1>1. x = TRUE => x \in BOOLEAN  OBVIOUS
<1>2. [FALSE]_<<x, v>> => [R!I(v)!Flip]_<<x, v>>  BY DEF R!I!Flip
<1> QED BY <1>1, <1>2, PTL DEF R!I!Fair, R!EnabledWrapper, R!I!Flip
(* the contradiction *)
THEOREM Absurd == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => FALSE
<1>1. (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => []<><<TRUE>>_x
  BY BadRule, R!Live, PTL
<1>2. [FALSE]_<<x, v>> => ~<<TRUE>>_x  OBVIOUS
<1> QED BY <1>1, <1>2, PTL
====
sany-rejects: Unknown operator: `R!EnabledWrapper'
