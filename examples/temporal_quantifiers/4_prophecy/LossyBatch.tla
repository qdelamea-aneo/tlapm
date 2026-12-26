----------------------------- MODULE LossyBatch -----------------------------
(* One prophecy variable whose value is a FUNCTION: for every message it    *)
(* predicts whether the message will be lost.  A batch of messages is in    *)
(* transit; the delivery step loses an arbitrary part of the batch.  The    *)
(* specification HSpec(fate) decides the fate of every message in advance.  *)
(* All the predictions are consumed by the same step (Deliver).             *)
EXTENDS TLAPS
CONSTANT Msg
VARIABLES in, out                    \* batch in transit, last batch received
vars == <<in, out>>

Init    == in = {} /\ out = {}
Send    == in = {} /\ in' \in (SUBSET Msg) \ {{}} /\ out' = out
Deliver == in # {} /\ in' = {} /\ out' \in SUBSET in
Spec    == Init /\ [][Send \/ Deliver]_vars

Fates          == [Msg -> {"ok", "lost"}]
HDeliver(fate) == /\ in # {} /\ in' = {}
                  /\ out' = {m \in in : fate[m] = "ok"}
                  /\ fate' \in Fates
HSend(fate)    == Send /\ fate' = fate
HSpec(fate)    == /\ Init /\ fate \in Fates
                  /\ [][HSend(fate) \/ HDeliver(fate)]_<<in, out, fate>>

Good(f) == out' = {m \in in : f[m] = "ok"}
P == INSTANCE AuxProphecy WITH           \* u, w: vars before, after the step
       Values <- Fates,
       Uses   <- LAMBDA u, w : u[1] # {} /\ w[1] = {},                (* Deliver *)
       Good   <- LAMBDA f, u, w : w[2] = {m \in u[1] : f[m] = "ok"}   (* Good(f) *)
-----------------------------------------------------------------------------
THEOREM Predict == Spec => \EE p : P!Prophecy(vars, p)
<1> DEFINE T == in \in SUBSET Msg
<1>1. T /\ Deliver => \E f \in Fates : Good(f)
  <2>1. SUFFICES ASSUME T, Deliver PROVE \E f \in Fates : Good(f)  OBVIOUS
  <2> DEFINE f == [m \in Msg |-> IF m \in out' THEN "ok" ELSE "lost"]
  <2>2. f \in Fates  BY DEF Fates
  <2>3. Good(f)  BY <2>1 DEF Good, Deliver
  <2> QED BY <2>2, <2>3
<1>2. Init => T  BY DEF Init
<1>3. T /\ [Send \/ Deliver]_vars => T'  BY DEF Send, Deliver, vars
<1>4. Fates # {}
  <2>1. [m \in Msg |-> "ok"] \in Fates  BY DEF Fates
  <2> QED BY <2>1
<1> HIDE DEF T
<1>5. Spec => P!Possible(vars)
  <2>1. T /\ [Send \/ Deliver]_vars => [P!PossibleNext(vars)]_vars
    BY <1>1 DEF P!PossibleNext, Good, Send, Deliver, vars
  <2>2. P!PossibleInit  BY <1>4 DEF P!PossibleInit
  <2> QED BY <2>1, <2>2, <1>2, <1>3, PTL DEF Spec, P!Possible
<1>6. P!Possible(vars) => \EE p : P!Prophecy(vars, p)
  BY P!ProphecyExists, AAElim
<1> QED BY <1>5, <1>6, PTL

THEOREM Implements == Spec => \EE fate : HSpec(fate)
<1>1. ASSUME NEW VARIABLE q PROVE Spec /\ P!Prophecy(vars, q) => \EE fate : HSpec(fate)
  <2>1. ASSUME NEW VARIABLE f
        PROVE  Spec /\ P!Prophecy(vars, q) /\ [](f = q) => HSpec(f)
    <3>1. /\ f = q /\ (f = q)' /\ [Send \/ Deliver]_vars
          /\ [P!ProphecyNext(vars, q)]_<<q, vars>>
          => [HSend(f) \/ HDeliver(f)]_<<in, out, f>>
      BY DEF P!ProphecyNext, Send, Deliver, HSend, HDeliver, vars
    <3>2. f = q /\ P!ProphecyInit(q) => f \in Fates  BY DEF P!ProphecyInit
    <3> QED BY <3>1, <3>2, PTL DEF Spec, P!Prophecy, HSpec
  <2> QED BY <2>1, EEIntro
<1> QED BY <1>1, Predict, EEElim

THEOREM Converse == (\EE fate : HSpec(fate)) => Spec
<1>1. ASSUME NEW VARIABLE f PROVE HSpec(f) => Spec
  <2>1. [HSend(f) \/ HDeliver(f)]_<<in, out, f>> => [Send \/ Deliver]_vars
    BY DEF HSend, HDeliver, Deliver, vars
  <2> QED BY <2>1, PTL DEF Spec, HSpec
<1> QED BY <1>1, EEElim
=============================================================================
