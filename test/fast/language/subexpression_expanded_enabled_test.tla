---- MODULE subexpression_expanded_enabled_test ----
(* G!1 is the call H(v), so that I!G!1!1 is <<y, 0>>.  INSTANCE replaces the
   call by the definition of H, whose part !1 is <<5, 6>>.  TLAPM refuses it. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE v
H(x) == <<<<5, 6>>, ENABLED (v' # x')>>
G == <<H(v), 2>>
====
VARIABLE y
I == INSTANCE Inner WITH v <- <<y, 0>>
THEOREM I!G!1!1 = <<y, 0>>
  OBVIOUS
====
command: ${TLAPM} --parser tlapm --toolbox 0 0 --nofp ${FILE}
command: ${TLAPM} --parser sany --toolbox 0 0 --nofp ${FILE}
stderr: The selector !1 leads into a call of an operator that TLAPM has replaced
stderr: status:proved
nostderr: status:failed
