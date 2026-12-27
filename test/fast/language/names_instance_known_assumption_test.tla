---- MODULE names_instance_known_assumption_test ----
(* The assumption of NamesAssumeDefined is one of this module.  So a proof that
   cites a theorem of I or J need not cite it, although the instances have
   definitions IsOne of their own. *)
EXTENDS NamesInstanceDefined, NamesAssumeDefined, TLAPS
J == INSTANCE NamesAssumeDefined
THEOREM I!V
  BY I!V
THEOREM c # 2
  BY ONLY I!V
THEOREM J!V
  BY J!V
C == c
K == INSTANCE NamesAssumeDefined WITH c <- C
THEOREM K!V
  BY K!V
====
nostderr: status:failed
