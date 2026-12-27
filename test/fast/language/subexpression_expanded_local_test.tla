---- MODULE subexpression_expanded_local_test ----
(* G!1!1 is 7, the argument of the call H(7). *)
EXTENDS TLAPS
---- MODULE Inner ----
LOCAL H(x) == <<<<x, 3>>, 5>>
G == <<H(7), 2>>
====
---- MODULE Outer ----
EXTENDS Inner
THEOREM G!1!1 = 7
  OBVIOUS
====
====
command: ${TLAPM} --parser tlapm --toolbox 0 0 --nofp ${FILE}
command: ${TLAPM} --parser sany --toolbox 0 0 --nofp ${FILE}
stderr: The selector !1 leads into a call of an operator that TLAPM has replaced
stderr: status:proved
nostderr: status:failed
