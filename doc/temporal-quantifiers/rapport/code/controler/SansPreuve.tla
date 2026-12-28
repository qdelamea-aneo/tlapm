---- MODULE SansPreuve ----
EXTENDS TLAPS
VARIABLE x

LEMMA L == x = 1

THEOREM T == x = 1
BY L
====
