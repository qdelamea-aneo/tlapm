---- MODULE subexpression_local_call_test ----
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
nostderr: status:failed
