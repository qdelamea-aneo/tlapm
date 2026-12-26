------------------------- MODULE SendSetUndoGeneral -------------------------
(* The theorem of SendSetUndoEE for an ARBITRARY set Data.  Its only        *)
(* OMITTED step is an instance of a proposed rule, EEProphecyArray:         *)
(* with the usable facts                                                    *)
(*     Pi # {}     and     [][\A d \in D : C(d) => \E i \in Pi : P(d, i)]_v *)
(* the goal is                                                              *)
(*     \EE p : /\ p \in [D -> Pi]                                           *)
(*             /\ [][/\ v' # v                                              *)
(*                   /\ p' \in [D -> Pi]                                    *)
(*                   /\ \A d \in D : IF C(d) THEN P(d, p[d])                *)
(*                                           ELSE p'[d] = p[d]]_<<p, v>>    *)
(* D, Pi constants; v, C, P as in EEProphecy, for each d.                   *)
EXTENDS SendSetUndoEE

THEOREM UndoEquivalence == (\EE y : SU(y)!SpecU) <=> \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE u PROVE SU(u)!SpecU => \EE y : SS(y)!Spec
  <2>1. \A d \in Data : Uses(u, d) => \E i \in Pi : Right(i)
    BY DEF Right, Pi
  <2>2. Pi # {}  BY DEF Pi
  <2>3. /\ Pi # {}
        /\ [][\A d \in Data : Uses(u, d) => \E i \in Pi : Right(i)]_<<x, u>>
    BY <2>1, <2>2, PTL
  <2>4. \EE q : Arr(u, Data, q)
    PROOF OMITTED                      (* RULE: BY <2>3, EEProphecyArray *)
  <2> QED BY <2>4, RefineUnderPredictions, PTL
<1>2. (\EE y : SU(y)!SpecU) => \EE y : SS(y)!Spec  BY <1>1, EEElim
<1> QED BY <1>2, Converse, PTL
=============================================================================
