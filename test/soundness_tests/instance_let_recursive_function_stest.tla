---- MODULE instance_let_recursive_function_stest ----
(* J!f[2] is J!f[1], that is 7.  The f in the definition of J!f was the one of
   this module. *)
EXTENDS Naturals, TLAPS
f == [x \in {1, 2} |-> 8]
THEOREM (LET J == INSTANCE instance_let_recursive_function_module IN J!f[2]) = 8
  BY DEF f
====
