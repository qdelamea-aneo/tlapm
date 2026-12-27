---- MODULE NamesAssumeDefined ----
(* For names_instance_defined_assumption_stest. *)
EXTENDS NamesConstant0
IsOne == c = 1
ASSUME One == IsOne /\ IsOne
THEOREM V == c = 1
  BY One DEF IsOne
====
