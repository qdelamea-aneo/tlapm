---- MODULE tquant_aaelim_freedef_stest ----
(* R1 attack "FreeDef2": \AA x : Foo(x) is true (theorem G and AAIntro in a
   context without assumptions), but it must not be instantiated with v,
   which occurs in the formula inside the hidden definition of Foo, under
   ENABLED.
   The theorem is false: Foo(v) is ENABLED (v' # v'), false for every
   behavior. *)
EXTENDS TLAPS
VARIABLES v, w
Foo(a) == ENABLED (a' # v')

THEOREM G == ASSUME NEW VARIABLE x PROVE Foo(x)
BY ExpandENABLED DEF Foo

THEOREM Foo(v)
<1>1. \AA x : Foo(x)  BY G, AAIntro
<1> QED BY <1>1, AAElim
====
