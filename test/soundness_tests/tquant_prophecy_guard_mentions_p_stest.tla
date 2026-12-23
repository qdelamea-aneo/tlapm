---- MODULE tquant_prophecy_guard_mentions_p_stest ----
(* The guard of the consequent mentions the prophecy variable p.
   The theorem is false for y = 0, 1, 0, 1, ...: the antecedent holds (the
   new value of y is in {0, 1}).  In the consequent, a step that changes y
   with p # y' would have to satisfy p = y', so every step that changes y
   has p = y' and takes the ELSE branch, p' = p.  Then p is constant and
   equal to the new value of y at every step, which is impossible. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ({0, 1} # {}) /\ [][\E i \in {0, 1} : i = y']_y
        => \EE p : /\ p \in {0, 1}
                   /\ [][y' # y /\ IF p # y' THEN p = y' /\ p' \in {0, 1}
                                              ELSE p' = p]_<<p, y>>
BY EEProphecy
====
