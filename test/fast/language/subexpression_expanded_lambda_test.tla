---- MODULE subexpression_expanded_lambda_test ----
(* G(...)!1 is the call Op(5), so that G(...)!1!1 is 5, and not the part 6 of the
   LAMBDA. *)
EXTENDS TLAPS
G(Op(_)) == <<Op(5), 24>>
THEOREM G(LAMBDA y : <<6, y>>)!1!1 = 5
  OBVIOUS
====
command: ${TLAPM} --parser tlapm --toolbox 0 0 --nofp ${FILE}
command: ${TLAPM} --parser sany --toolbox 0 0 --nofp ${FILE}
stderr: The selector !1 leads into a call of an operator that TLAPM has replaced
stderr: status:proved
nostderr: status:failed
