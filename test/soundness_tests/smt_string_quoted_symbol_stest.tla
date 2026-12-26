---- MODULE smt_string_quoted_symbol_stest ----
(* The string ended the quoted name of an axiom in the SMT file, and the rest
   of it was read as commands. *)
EXTENDS TLAPS
THEOREM "a|)) (assert false) (assert (! true :named |b" = "c"
  BY SMT
====
