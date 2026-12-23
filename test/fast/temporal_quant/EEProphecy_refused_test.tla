---- MODULE EEProphecy_refused_test ----
(* Uses of EEProphecy that are refused although the theorems are true (as
   far as we know).  Each theorem below has exactly one obligation, which
   must fail. *)
EXTENDS Integers, TLAPS
VARIABLES x, y
CONSTANT S

(* the prediction is used under ENABLED *)
THEOREM R1 == (S # {}) /\ [][\E i \in S : ENABLED (x' = i)]_x
              => \EE p : /\ p \in S
                         /\ [][x' # x /\ ENABLED (x' = p) /\ p' \in S]_<<p, x>>
BY EEProphecy

(* the new prediction is taken in another set *)
THEOREM R2 == (S # {}) /\ [][\E i \in S : x' = i]_x
              => \EE p : /\ p \in S
                         /\ [][x' # x /\ x' = p /\ p' \in S \cup S]_<<p, x>>
BY EEProphecy

(* the premise is written with a subscript that is not the v of the goal *)
THEOREM R3 == (S # {}) /\ [][\E i \in S : x' = i]_<<x, x>>
              => \EE p : /\ p \in S
                         /\ [][x' # x /\ x' = p /\ p' \in S]_<<p, x>>
BY EEProphecy
====
stderr: 3/[0-9]+ obligations failed
