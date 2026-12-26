---- MODULE subexpression_at_definition_stest ----
(* O!1!@ is LAMBDA u : a = {}. The definition of z was put under the parameter
   u without a change of its indices, so that z was read as b. *)
EXTENDS TLAPS
a == {}
b == {{}}
O == LET z == a IN \A u : z = {}
App(F(_)) == F(1)
THEOREM ~ App(O!1!@)
  BY DEF App, a, b
====
