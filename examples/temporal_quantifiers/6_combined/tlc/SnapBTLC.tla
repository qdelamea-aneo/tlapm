------------------------------- MODULE SnapBTLC -------------------------------
(* TLC check of SnapStep2: SnapLate    with the prophecy array p and the       *)
(* set-valued stuttering variable q implements SnapSpec.                       *)
EXTENDS SnapLate
CONSTANTS MaxLen
VARIABLES p, q
Pi == 1..MaxLen
Done(i) == seen[i] # << >> /\ p[i] =< Len(seen[i])
Lin == INSTANCE SnapSpec WITH
  out <- [i \in Readers |-> IF rd[i] # Busy THEN rd[i]
                            ELSE IF Done(i) /\ i \notin q THEN seen[i][p[i]] ELSE Busy]
InitA == Init /\ p \in [Readers -> Pi] /\ q = {}
NextA == \/ /\ q = {} /\ Next /\ p' \in [Readers -> Pi]
            /\ \A i \in Readers :
                 IF seen[i] # << >> /\ seen'[i] = << >>
                   THEN p[i] \in 1..Len(seen[i]) /\ rd'[i] = seen[i][p[i]]
                   ELSE p'[i] = p[i]
            /\ q' = {i \in Readers : Done(i)' /\ ~Done(i)}
         \/ /\ UNCHANGED <<vars, p>> /\ \E i \in q : q' = q \ {i}
SpecA == InitA /\ [][NextA]_<<vars, p, q>>
Bound == \A i \in Readers : Len(seen[i]) =< MaxLen
Refines == Lin!Spec
================================================================================
