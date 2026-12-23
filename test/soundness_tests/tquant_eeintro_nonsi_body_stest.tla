---- MODULE tquant_eeintro_nonsi_body_stest ----
(* R1 attack "NonSIBody" (variable witness).  The formula A contains a
   temporal quantifier whose body is an action; its truth depends on steps
   that change only the bound variable of an enclosing quantifier.
   With the semantics of \EE that the rules assume, the theorem is false
   for a behavior in which v is always 0, the first step changes only the
   variable named x, and the second step changes y: A holds (no stuttering
   step can be inserted before a step that changes y ... in the behavior
   seen through the outer quantifier), but [](x = 0) /\ A fails for every
   candidate.  Such formulas are refused as ill formed. *)
EXTENDS TLAPS
VARIABLES v, y
A == ~ \EE q : (y' # y)

THEOREM ASSUME A, [](v = 0) PROVE \EE x : [](x = 0) /\ A
<1>1. [](v = 0) /\ A  BY PTL
<1> QED BY <1>1, EEIntro
====
