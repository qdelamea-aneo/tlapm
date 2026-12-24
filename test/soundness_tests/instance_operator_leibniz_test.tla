---- MODULE instance_operator_leibniz_test ----

\* M is a constant module, so its constants can be replaced by any expression,
\* but operators must be Leibniz.  From d' = d for all constants d, it does not
\* follow that x' = x.  The last theorem is false for a step that changes x.
---- MODULE M ----
CONSTANT c, P(_)
THEOREM T == (\A d : P(d)) => P(c)
OBVIOUS
====

VARIABLE x

I == INSTANCE M WITH c <- x, P <- LAMBDA a : a' = a

THEOREM x' = x
<1>1. \A d : d' = d
  OBVIOUS
<1> QED
  BY <1>1, I!T

====
result: 3
stderr: Error in instantiating module 'M': A non-Leibniz operator substituted for 'P'
sany-rejects: A non-Leibniz operator substituted for 'P'.
