---- MODULE strings_special_characters_test ----
(* Isabelle reads a single quote between two other characters as a part of the
   string.  The assertions about two strings have different names in the SMT
   file, also if they differ only in characters that a name cannot contain. *)
EXTENDS TLAPS
THEOREM ASSUME NEW x \in {"it's", "b"}, NEW S, S = {} PROVE S \in {{}, {x}}
  BY Isa
THEOREM "a'b" # "a'c"
  BY Isa
THEOREM "é" \in STRING /\ "è" \in STRING
  BY SMT
THEOREM "a|" # "b" /\ "a\\" # "b" /\ "a|" # "a\\"
  BY SMT
====
nostderr: status:failed
