---- MODULE cited_fact_capture_domain_stest ----
(* As cited_fact_capture_stest, for a declaration with a domain. *)
EXTENDS TLAPS
THEOREM ASSUME NEW S, \A u \in S : u = u, NEW c \in S
        PROVE  \A u \in S : u = c
BY (\A u \in S : u = c)
====
