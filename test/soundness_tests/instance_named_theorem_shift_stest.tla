------------- MODULE instance_named_theorem_shift_stest --------------

\* I(TRUE)!P is TRUE and I(FALSE)!P is FALSE, so the theorem is false.  In
\* the instance, v must not refer to the theorem Named instead of the parameter of I
\* (https://github.com/tlaplus/tlapm/issues/385).

EXTENDS TLAPS

---- MODULE Inner ----
VARIABLE v

THEOREM Named == TRUE
OBVIOUS

P == v
======================

I(w) == INSTANCE Inner WITH v <- w

THEOREM I(TRUE)!P => I(FALSE)!P
BY DEF I!P

============================================================
