---- MODULE names_submodule_extended_later_stest ----
(* T extends U, where D is the definition of NamesTwo.  The LOCAL definition
   of D that is written between U and T has the text of the one in NamesLocal,
   which comes before U; it is not the D of T2 nevertheless. *)
EXTENDS NamesLocal, TLAPS
---- MODULE U ----
INSTANCE NamesTwo
THEOREM T2 == D = 2
BY DEF D
====
LOCAL D == 1
---- MODULE T ----
EXTENDS U
THEOREM FALSE
BY T2, 1 # 2 DEF D, T2
====
====
