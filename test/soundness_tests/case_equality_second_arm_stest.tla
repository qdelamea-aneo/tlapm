------------- MODULE case_equality_second_arm_stest --------------

\* The fact (CASE FALSE -> 1 [] TRUE -> 3) = 2 of the last step is false.
\* It is cited without being proved, and must not be taken for the visible
\* fact <1>1, from which it differs only in the second arm of the CASE.
\* The theorem is false.

EXTENDS TLAPS, Integers

THEOREM FALSE
<1>1. (CASE FALSE -> 1 [] TRUE -> 2) = 2
    OBVIOUS
<1>2. 2 = 3
    BY <1>1, (CASE FALSE -> 1 [] TRUE -> 3) = 2
<1> QED
    BY <1>2

============================================================
