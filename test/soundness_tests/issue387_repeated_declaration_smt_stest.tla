---- MODULE issue387_repeated_declaration_smt_stest ----

\* See https://github.com/tlaplus/tlapm/issues/387 (second part).
\*
\* The assumptions hold when the first x is 0 and the second x is 1:
\* Ap(LAMBDA y : y = x) is 0 = x.
\*
\* The SMT encoding replaces each application of Ap to a LAMBDA by a
\* new symbol, and uses the same symbol for two applications whose
\* arguments are equal up to the names of the declarations that occur
\* in them.  The two declarations of x have the same name.

EXTENDS TLAPS

VARIABLE x

Ap(Op(_)) == Op(0)

THEOREM ASSUME Ap(LAMBDA y : y = x),
               NEW STATE x, ~Ap(LAMBDA y : y = x)
        PROVE  FALSE
<1> HIDE DEF Ap
<1> QED BY SMT

====
sany-rejects: Multiply-defined symbol
