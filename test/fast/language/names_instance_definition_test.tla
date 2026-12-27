---- MODULE names_instance_definition_test ----
(* Submodules use definitions of this module that depend on a declaration that
   an instance replaces.  A definition stands for its expansion, so the
   instance replaces the declaration there too. *)
EXTENDS NamesConstant, NamesVariable, TLAPS
D == <<c, c>>
DD(a) == <<D, a>>
vars == <<x, y>>
---- MODULE U ----
EXTENDS NamesConstant
G == DD(c)
====
I == INSTANCE U WITH c <- 5
THEOREM I!G = <<<<5, 5>>, 5>>
  BY DEF I!G
THEOREM I!P = <<5>>
  BY DEF I!P
---- MODULE V ----
EXTENDS NamesVariable
Next == x' = x /\ y' = y
Stutter == UNCHANGED vars
Spec == [][Next]_vars
THEOREM Same == Next => Stutter
  BY DEF Next, Stutter, vars
====
VARIABLE h
J == INSTANCE V WITH x <- h
THEOREM J!Next => h' = h
  BY DEF J!Next
THEOREM J!Stutter <=> <<h, y>>' = <<h, y>>
  BY DEF J!Stutter
THEOREM J!Next => J!Stutter
  BY J!Same
====
nostderr: status:failed
