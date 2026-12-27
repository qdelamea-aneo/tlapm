---- MODULE NamesAssumeDefined ----
(* For names_instance_known_assumption_test. *)
EXTENDS NamesConstant
IsOne == c = 1
ASSUME One == IsOne
THEOREM V == c # 2
  BY One DEF IsOne
====
