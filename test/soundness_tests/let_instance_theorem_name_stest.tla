---- MODULE let_instance_theorem_name_stest ----
(* N!D mentions the name of a theorem of ScopeTheorem.  The theorem was removed
   from the definitions of the LET, and N!D became \A u \in BOOLEAN : u. *)
EXTENDS TLAPS
THEOREM ~(LET N == INSTANCE ScopeTheorem IN N!D)
OBVIOUS
====
sany-rejects: Operator "T" not found
