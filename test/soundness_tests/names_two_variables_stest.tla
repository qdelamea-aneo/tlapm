---- MODULE names_two_variables_stest ----
(* NamesNext1 and NamesNext2 declare two variables with the name x, so T1 is
   true and T2 is false.  If both were one variable in U2, then T2 would be
   true there, and V would use it for the two variables. *)
EXTENDS NamesNext1, TLAPS
---- MODULE U1 ----
EXTENDS NamesNext2
THEOREM T1 == ENABLED (F /\ G)
BY ExpandENABLED DEF F, G
====
---- MODULE U2 ----
EXTENDS NamesNext1, NamesNext2
THEOREM T2 == ~ ENABLED (F /\ G)
BY ExpandENABLED DEF F, G
====
---- MODULE V ----
EXTENDS U1, U2
THEOREM FALSE
BY T1, T2
====
====
