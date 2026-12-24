---- MODULE instance_enabled_primed_nested_stest ----
(* The module InstEnB has an instantiated ENABLED under a prime inside
   ENABLED; it is instantiated here.  I1!F is ENABLED (y' = 0 /\ y' = 1), that
   is FALSE, and I1!TB says so.  Wrong is false in a state with y = 0; with
   I1!TB it gave y # 0. *)
EXTENDS TLAPS
VARIABLE y
I1 == INSTANCE InstEnB WITH x <- y
THEOREM Wrong == I1!F <=> (y = 0)
BY ExpandENABLED DEF I1!F, I1!I0!En
====
