------------- MODULE case_equality_later_guard_stest --------------

\* The same as case_equality_second_arm_stest, where the CASE expressions
\* have three arms and differ only in the guards of the last two.  The
\* second CASE is 3, so the cited fact is false, and so is the theorem.

EXTENDS TLAPS, Integers

THEOREM FALSE
<1>1. (CASE FALSE -> 1 [] TRUE -> 2 [] FALSE -> 3) = 2
    OBVIOUS
<1>2. 2 = 3
    BY <1>1, (CASE FALSE -> 1 [] FALSE -> 2 [] TRUE -> 3) = 2
<1> QED
    BY <1>2

============================================================
