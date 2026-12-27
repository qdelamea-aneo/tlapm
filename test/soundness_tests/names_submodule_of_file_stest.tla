---- MODULE names_submodule_of_file_stest ----
(* T is a submodule of NamesInner, where its D is 2.  It is not read again
   here, where NamesLocal has another D. *)
EXTENDS NamesLocal, NamesInner, TLAPS
I == INSTANCE T
THEOREM FALSE
BY I!T3, 1 # 2 DEF I!T3, I!D
====
