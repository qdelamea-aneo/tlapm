---- MODULE WitnessGrouping_test ----
EXTENDS Integers, TLAPS
(* The witness is a conjunction inside a conjunction, or a disjunction inside a
   disjunction: F[witness/b] and the fact are grouped differently. *)
VARIABLES x, s, h
F1(b) == [][x = 1 /\ b /\ x' = 2]_x
F2(b) == [][x = 1 /\ ~b /\ x' = 2]_x
F3(b) == [][x = 1 \/ b \/ x' = 2]_x
F4(b) == [](b /\ x = 1)
F5(b) == [][\A n \in b : n =< x']_<<x, b>>
F6(b) == [](b \/ x = 1)
st == x = 1 /\ s = 0
ds == x = 1 \/ s = 0
THEOREM ASSUME F1(st) PROVE \EE b : F1(b)
BY EEIntro
THEOREM ASSUME F2(st) PROVE \EE b : F2(b)
BY EEIntro
THEOREM ASSUME F3(ds) PROVE \EE b : F3(b)
BY EEIntro
THEOREM ASSUME F4(st) PROVE \EE b : F4(b)
BY EEIntro
THEOREM ASSUME F5(IF s = 0 THEN h ELSE s) PROVE \EE b : F5(b)
BY EEIntro
THEOREM ASSUME F6(ds) PROVE \EE b : F6(b)
BY EEIntro
THEOREM ASSUME F1(ds) PROVE \EE b : F1(b)
BY EEIntro
F7(b, c) == [][x = 1 /\ b /\ x' = 2 /\ c]_<<x, s>>
THEOREM ASSUME F7(st, st \/ x = 3) PROVE \EE b, c : F7(b, c)
BY EEIntro
THEOREM ASSUME \AA b : (F1(b) => F4(b)) PROVE F1(st) => F4(st)
BY AAElim
(* fairness of an action that is a conjunction *)
F8(b) == WF_<<x, s>>(x = 1 /\ b /\ x' = 2 /\ s' = s)
F9(b) == \/ b
         \/ <><<x = 1 /\ x' = 2>>_x /\ []<>(x = 1 \/ (b \/ x = 2))
THEOREM ASSUME F8(s) PROVE \EE b : F8(b)
BY EEIntro
THEOREM ASSUME F8(st) PROVE \EE b : F8(b)
BY EEIntro
THEOREM ASSUME F9(st) PROVE \EE b : F9(b)
BY EEIntro
THEOREM ASSUME F9(ds) PROVE \EE b : F9(b)
BY EEIntro
THEOREM ASSUME \AA b : F8(b) PROVE F8(st)
BY AAElim
====
stderr: All [0-9]+ obligations proved
