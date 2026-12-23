------------- MODULE label_temporal_exists_stest --------------

\* P(y)!lab(y) is \A c : [](y = c).  The theorem is false, because y is
\* not equal to every constant c.

EXTENDS TLAPS

VARIABLE y

P(a) == \EE x : lab(x) :: \A c : [](x = c)

THEOREM P(y)!lab(y)
<1>1. y = y
    OBVIOUS
<1> QED
    BY <1>1, PTL

============================================================
