---- MODULE OuvertLocal ----
(* Defaut non corrige : la definition LOCAL du second module prend la place de celle du premier. *)
EXTENDS Premier, Second
THEOREM ~Inv
BY DEF Inv
====
