---- MODULE names_two_constants_stest ----
(* The assumptions are about two different constants. *)
EXTENDS NamesConstant1, NamesConstant2, TLAPS
THEOREM FALSE
BY H1, H2
====
