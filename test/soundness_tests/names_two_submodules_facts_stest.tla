---- MODULE names_two_submodules_facts_stest ----
(* A!T and T are two modules.  J!K!U!2 is the W of A!T for d = 2, which is
   2 = 1, and not J!W, which is 2 = 2. *)
EXTENDS TLAPS
---- MODULE A ----
CONSTANT d
---- MODULE T ----
ASSUME W == d = 1
====
---- MODULE S ----
EXTENDS T
U == <<13, W>>
====
====
---- MODULE T ----
EXTENDS A
ASSUME W == d = 2
K == INSTANCE S
====
J == INSTANCE T WITH d <- 2
THEOREM J!K!U!2
  BY DEF J!W
====
