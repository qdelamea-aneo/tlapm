---- MODULE subexpression_expanded_lambda_instance_test ----
(* I!G!1 is the call Op(5), so that I!G!1!1 is 5, and not the part 6 of the
   LAMBDA. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT Op(_)
G == <<Op(5), 24>>
====
I == INSTANCE Inner WITH Op <- LAMBDA y : <<6, y>>
THEOREM I!G!1!1 = 5
  OBVIOUS
====
command: ${TLAPM} --parser tlapm --toolbox 0 0 --nofp ${FILE}
command: ${TLAPM} --parser sany --toolbox 0 0 --nofp ${FILE}
stderr: The selector !1 leads into a call of an operator that TLAPM has replaced
stderr: status:proved
nostderr: status:failed
