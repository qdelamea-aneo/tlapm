---- MODULE definition_twice_test ----
(* It is not legal to define Z twice.  FALSE was proved here: Q contains the
   units of Inner, and they were read again with the last definition of Z. *)
EXTENDS TLAPS
Z == 1
---- MODULE Inner ----
D == Z
THEOREM TZ == D = 1
  BY DEF D, Z
====
Z == 2
---- MODULE Q ----
EXTENDS Inner
THEOREM FALSE
  BY TZ DEF D, Z
====
====
result: 3
stderr: (is already defined|already defined or declared)
nostderr: status:proved
