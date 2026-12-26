---- MODULE string_escape_test ----
(* Isabelle read this escape sequence as the letter A (code 65), the other
   provers compared the strings as they are written: FALSE was proved.  It is
   not legal TLA+. *)
EXTENDS TLAPS
THEOREM FALSE
<1>1. "\065" = "A" BY Isa
<1>2. "\065" # "A" BY CVC5
<1> QED BY <1>1, <1>2
====
result: 3
stderr: (escape sequence .0 in a string|Lexical error)
nostderr: status:proved
