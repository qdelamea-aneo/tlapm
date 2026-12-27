---- MODULE subexpression_instance_cdot_call_stest ----
(* The second action of the instance of D!1 is about the next value of v, but
   compares it with the current value of v in the middle state. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE v
Cd(x) == (v' = v) \cdot (v' # x)
D == <<Cd(v), 2>>
====
VARIABLE y
I == INSTANCE Inner WITH v <- <<y>>
THEOREM I!D!1
  BY ExpandCdot DEF I!Cd
====
sany-rejects: a part of a definition of an instance with a call
