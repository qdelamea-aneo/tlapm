---- MODULE isabelle_string_quotes_stest ----
(* Two single quotes ended the string in the Isabelle file, and the rest of it
   was read as a part of the formula. *)
EXTENDS TLAPS
THEOREM "a'') = (''a'')) = ((''c" = "c"
  BY Isa
====
