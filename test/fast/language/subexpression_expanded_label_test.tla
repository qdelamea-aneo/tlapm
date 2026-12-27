---- MODULE subexpression_expanded_label_test ----
(* The label of the definition of K is not a label of G. *)
EXTENDS TLAPS
---- MODULE Inner ----
LOCAL K(z) == <<lab :: 3, 5>>
G == <<K(7), lab :: 8>>
====
---- MODULE Outer ----
EXTENDS Inner
THEOREM G!lab = 8
  OBVIOUS
====
====
command: ${TLAPM} --parser tlapm --toolbox 0 0 --nofp ${FILE}
command: ${TLAPM} --parser sany --toolbox 0 0 --nofp ${FILE}
stderr: The label lab leads into a call of an operator that TLAPM has replaced
stderr: status:proved
nostderr: status:failed
