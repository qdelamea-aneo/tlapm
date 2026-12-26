---- MODULE enabledrewrites_case_two_guards_stest ----
(* Two guards are true. The left-hand side is FALSE if TRUE is not the value
   that CHOOSE v : v \in {TRUE, FALSE} chooses, the right-hand side is TRUE. *)
EXTENDS TLAPS
VARIABLE x

THEOREM ENABLED (CASE TRUE -> x' = 0 [] TRUE -> x' = 1)
        <=> (CASE TRUE -> ENABLED (x' = 0) [] TRUE -> ENABLED (x' = 1))
  BY ENABLEDrewrites
====
