---- MODULE ReservedName_DEF_test ----
(* A module may define an operator named EnabledWrapper or CdotWrapper:
   it is an ordinary operator.  But these names are reserved in DEF (they
   were the names of tlapm's internal form of ENABLED and \cdot, and
   expanding them was unsound): the DEF is reported and ignored, so that
   the second theorem, which needs the definition, is not proved.  The
   rules for temporal quantifiers do not expand such a definition either
   (third theorem). *)
EXTENDS TLAPS
VARIABLE x
EnabledWrapper(Op(_)) == Op(x)
Other(Op(_)) == Op(x)
THEOREM T1 == Other(LAMBDA a : a = x)
BY DEF Other
THEOREM T2 == EnabledWrapper(LAMBDA a : a = x)
BY DEF EnabledWrapper
H == INSTANCE AuxHistory WITH Init <- LAMBDA u : u, Update <- LAMBDA u, w, g : g
THEOREM T3 == \EE h : (h = EnabledWrapper(LAMBDA a : a)) /\ [][x' # x /\ h' = h]_<<h, x>>
BY H!HistoryExists, AAElim
====
stderr: EnabledWrapper. cannot be used in a DEF clause
stderr: the definition of EnabledWrapper cannot be unfolded
stderr: 2/[0-9]+ obligations failed
