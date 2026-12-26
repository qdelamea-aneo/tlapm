-------------------------- MODULE AuxProphecyArray --------------------------
(***************************************************************************)
(* ARRAYS OF PREDICTIONS: several predictions that are open at the same    *)
(* time, one for each element of a constant set Index, which may be        *)
(* infinite.  p[d] is the prediction for d; it is an element of Values.    *)
(*                                                                         *)
(* Use it when the implementation makes several choices, each at its own   *)
(* moment, and the specification has made them before; for one choice use  *)
(* AuxProphecy.  You give, besides the constants Index and Values,         *)
(* two constant operators.  A step changes v from u to w:                  *)
(*   Uses(d, u, w)      this step is the one that p[d] predicts;           *)
(*   Good(d, i, u, w)   the prediction i for d agrees with this step.      *)
(*                                                                         *)
(* You must prove Possible(v): whenever a step uses the prediction for d,  *)
(* some element of Values agrees with it.  Then p exists such that         *)
(*   - p[d] agrees with the next step that uses the prediction for d;      *)
(*   - p[d] does not change before that step; this step replaces it by a   *)
(*     new prediction.                                                     *)
(* If no later step uses the prediction for d, p[d] can be any element of  *)
(* Values: a refinement mapping must also be right in this case.           *)
(*                                                                         *)
(* EXAMPLE.  A set S of messages is waiting.  At each step one message     *)
(* leaves it: it is received (added to R), or lost.  The specification     *)
(* decides the fate of a message when it is sent; p[d] predicts it.        *)
(*                                                                         *)
(*   Send(d) == d \notin S /\ S' = S \cup {d} /\ R' = R                    *)
(*   Recv(d) == d \in S /\ S' = S \ {d} /\ R' = R \cup {d}                 *)
(*   Lose(d) == d \in S /\ S' = S \ {d} /\ R' = R                          *)
(*   Next    == \E d \in Msg : Send(d) \/ Recv(d) \/ Lose(d)               *)
(*                                                                         *)
(*   P == INSTANCE AuxProphecyArray WITH       u, w: values of <<S, R>>    *)
(*          Index  <- Msg,                                                 *)
(*          Values <- {"recv", "lose"},                                    *)
(*          Uses   <- LAMBDA d, u, w : d \in u[1] /\ d \notin w[1],        *)
(*          Good   <- LAMBDA d, i, u, w : (i = "recv") <=> (d \in w[2])    *)
(*                                                                         *)
(*   THEOREM Impl => \EE p : P!Prophecy(<<S, R>>, p)                       *)
(*   <1>1. P!PossibleInit                     BY DEF P!PossibleInit        *)
(*   <1>2. [Next]_<<S, R>> => [P!PossibleNext(<<S, R>>)]_<<S, R>>          *)
(*     BY DEF Next, Send, Recv, Lose, P!PossibleNext                       *)
(*   <1>3. P!Possible(<<S, R>>) => \EE p : P!Prophecy(<<S, R>>, p)         *)
(*     BY P!ProphecyExists, AAElim                                         *)
(*   <1>. QED  BY <1>1, <1>2, <1>3, PTL DEF Impl, P!Possible               *)
(*                                                                         *)
(* The hidden variable of the specification (which of the waiting messages *)
(* will be received) is then the state function                            *)
(* {d \in S : p[d] = "recv"}.                                              *)
(***************************************************************************)
CONSTANTS Index, Values, Uses(_, _, _), Good(_, _, _, _)

PossibleInit    == Values # {}
PossibleNext(v) == \A d \in Index : Uses(d, v, v') => \E i \in Values : Good(d, i, v, v')
Possible(v)     == PossibleInit /\ [][PossibleNext(v)]_v

ProphecyInit(p)    == p \in [Index -> Values]
ProphecyNext(v, p) == /\ v' # v
                      /\ p' \in [Index -> Values]
                      /\ \A d \in Index : IF Uses(d, v, v') THEN Good(d, p[d], v, v')
                                                            ELSE p'[d] = p[d]
Prophecy(v, p)     == ProphecyInit(p) /\ [][ProphecyNext(v, p)]_<<p, v>>

THEOREM ProphecyExists == \AA v : Possible(v) => \EE p : Prophecy(v, p)
=============================================================================
