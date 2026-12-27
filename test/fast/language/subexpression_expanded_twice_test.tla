---- MODULE subexpression_expanded_twice_test ----
(* G!1!1 is 7, the argument of the call H(7).  It is not <<7>>, which is the
   argument of the call of K in the definition of H. *)
EXTENDS TLAPS
---- MODULE Inner ----
LOCAL K(z) == <<z, 5>>
LOCAL H(x) == K(<<x>>)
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
