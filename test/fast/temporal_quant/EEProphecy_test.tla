---- MODULE EEProphecy_test ----
(* The rule EEProphecy: accepted shapes. *)
EXTENDS Integers, TLAPS
VARIABLES x, y
CONSTANT S

(* without guard; the premises are the antecedents of the goal *)
THEOREM P1 == (S # {}) /\ [][\E i \in S : x' = i]_x
              => \EE p : /\ p \in S
                         /\ [][x' # x /\ x' = p /\ p' \in S]_<<p, x>>
BY EEProphecy

(* with a guard; the premises are usable facts; the predicted action is a
   conjunction and is given through definitions *)
Send == y = 0 /\ y' = 1
P(i) == x' = i /\ i # 0
PR(p) == /\ p \in Int
         /\ [][/\ <<x, y>>' # <<x, y>>
               /\ IF Send THEN P(p) /\ p' \in Int ELSE p' = p]_<<p, <<x, y>>>>
THEOREM P2 == ASSUME Int # {}, [][Send => \E i \in Int : P(i)]_<<x, y>>
              PROVE  \EE p : PR(p)
BY EEProphecy
====
stderr: All [0-9]+ obligations proved
