---- MODULE set_map_domains_rewrite_stest ----
(* The option replaces the membership by a formula with quantifiers, which
   exchanged the domains of a and b.  The set is {1}. *)
EXTENDS TLAPS, Naturals
THEOREM 2 \in {a : a \in {1}, b \in {2}}
BY SMT
====
flags: --debug rw
