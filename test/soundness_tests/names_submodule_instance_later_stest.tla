---- MODULE names_submodule_instance_later_stest ----
(* T extends U, where J!H is the definition of NamesTwo.  The later instance J
   of this module defines J!H too, as the H of NamesOne, which V has in
   common with this module. *)
EXTENDS NamesOne, TLAPS
---- MODULE U ----
J == INSTANCE NamesTwo
THEOREM T2 == J!H = 2
BY DEF J!H
====
---- MODULE V ----
EXTENDS NamesOne
G == 3
====
J == INSTANCE V
---- MODULE T ----
EXTENDS U
THEOREM FALSE
BY T2, 1 # 2 DEF J!H, T2
====
====
