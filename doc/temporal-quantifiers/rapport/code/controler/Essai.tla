---- MODULE Essai ----
EXTENDS TLAPS
VARIABLE x

THEOREM Vrai == \EE h : [](h = x)
<1>1. x = x         OBVIOUS
<1>2. [](x = x)     BY <1>1, PTL
<1>. QED            BY <1>2, EEIntro

THEOREM Faux == \EE h : [](h = x) /\ [](h = 0)
<1>1. x = x         OBVIOUS
<1>2. [](x = x)     BY <1>1, PTL
<1>. QED            BY <1>2, EEIntro
====
