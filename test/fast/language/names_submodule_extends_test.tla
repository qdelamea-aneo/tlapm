---- MODULE names_submodule_extends_test ----
(* What a name means in a submodule that extends another one. *)
EXTENDS NamesLocal, NamesNested, TLAPS
---- MODULE U ----
D == 2
THEOREM T2 == D = 2
  BY DEF D
====
LOCAL D == 1
---- MODULE T ----
(* D is the one of U, not the LOCAL definition of the enclosing module. *)
EXTENDS U
THEOREM D = 2
  BY DEF D
====
---- MODULE W ----
(* V is a submodule of NamesNested.  Its K is an instance of NamesBase; the K
   of NamesNested itself is LOCAL. *)
EXTENDS V
THEOREM K!R = 1 /\ G = <<1, 2>>
  BY DEF K!R, G
====
====
nostderr: status:failed
