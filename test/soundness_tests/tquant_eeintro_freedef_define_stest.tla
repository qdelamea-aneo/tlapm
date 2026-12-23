---- MODULE tquant_eeintro_freedef_define_stest ----
(* As tquant_eeintro_freedef_stest, with a definition made in the proof
   (DEFINE) and hidden: the witness variable v occurs in the body of the
   quantifier only inside the definition of Foo.
   The theorem is false: \EE x : ~ENABLED (x' # v') is false for every
   behavior. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM \EE x : ~ ENABLED (x' # v')
<1> DEFINE Foo(a) == ~ ENABLED (a' # v')
<1>1. Foo(v)  BY ExpandENABLED
<1>2. (\EE x : Foo(x)) => (\EE x : ~ ENABLED (x' # v'))  BY PTL
<1> HIDE DEF Foo
<1>3. \EE x : Foo(x)  BY <1>1, EEIntro
<1> QED BY <1>2, <1>3, PTL
====
