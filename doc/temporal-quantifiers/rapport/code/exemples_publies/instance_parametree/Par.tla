---- MODULE Par ----
EXTENDS TLAPS, Integers
VARIABLE x
I(h) == INSTANCE M
THEOREM T1 == ASSUME NEW VARIABLE h PROVE I(h)!Spec => [](x = h)
BY I(h)!L, PTL
THEOREM T2 == (\EE h : I(h)!Spec) => \EE k : [](x = k)
<1>1. SUFFICES ASSUME NEW VARIABLE h, I(h)!Spec PROVE \EE k : [](x = k)
  BY EEElim
<1>2. [](x = h)  BY <1>1, I(h)!L, PTL
<1>. QED BY <1>2, EEIntro
====
