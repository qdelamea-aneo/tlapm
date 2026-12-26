--------------------- MODULE ProphecyArrayExample ---------------------
(* An array of predictions, one for each message.  See AuxProphecyArray. *)
EXTENDS TLAPS
CONSTANT Msg
VARIABLES S, out           \* S: the messages under way
Fate == {"received", "lost"}
Send(d)   == d \notin S /\ S' = S \cup {d} /\ out' = <<d, "sent">>
End(d, i) == d \in S /\ S' = S \ {d} /\ out' = <<d, i>>
Next == \E d \in Msg : Send(d) \/ \E i \in Fate : End(d, i)
Impl == S = {} /\ out = << >> /\ [][Next]_<<S, out>>

SEnd(f, d) == /\ End(d, f[d])
              /\ \E i \in Fate : f' = [f EXCEPT ![d] = i]
SNext(f)   == \E d \in Msg : (Send(d) /\ f' = f) \/ SEnd(f, d)
Spec(f)    == /\ S = {} /\ out = << >> /\ f \in [Msg -> Fate]
              /\ [][SNext(f)]_<<S, out, f>>

P == INSTANCE AuxProphecyArray WITH
       Index  <- Msg,
       Values <- Fate,
       Uses   <- LAMBDA d, u, w : d \in u[1] /\ d \notin w[1],
       Good   <- LAMBDA d, i, u, w : w[2] = <<d, i>>

PStep(p) == P!ProphecyNext(<<S, out>>, p)   \* short name: helps SMT

THEOREM Impl => \EE f : Spec(f)
<1>. DEFINE v == <<S, out>>
<1>1. P!Possible(v) => \EE p : P!Prophecy(v, p)
  BY P!ProphecyExists, AAElim
<1>2. Impl => P!Possible(v)
  <2>1. P!PossibleInit                  BY DEF P!PossibleInit, Fate
  <2>2. [Next]_v => [P!PossibleNext(v)]_v
    BY DEF Next, Send, End, P!PossibleNext
  <2>. QED  BY <2>1, <2>2, PTL DEF Impl, P!Possible
<1>3. ASSUME NEW VARIABLE p
      PROVE  P!Prophecy(v, p) => (Impl => \EE f : Spec(f))
  <2>1. P!ProphecyInit(p) => p \in [Msg -> Fate]
    BY DEF P!ProphecyInit
  <2>2. ASSUME p \in [Msg -> Fate], Next, PStep(p)
        PROVE  p' \in [Msg -> Fate] /\ SNext(p)
    <3>1. PICK d \in Msg : Send(d) \/ \E i \in Fate : End(d, i)
      BY <2>2 DEF Next
    <3>2. CASE Send(d)
      BY <2>2, <3>2 DEF PStep, P!ProphecyNext, Send, SNext
    <3>3. ASSUME NEW i \in Fate, End(d, i)
          PROVE  p' \in [Msg -> Fate] /\ SNext(p)
      <4>1. /\ p' \in [Msg -> Fate]
            /\ p[d] = i /\ p' = [p EXCEPT ![d] = p'[d]]
        BY <2>2, <3>3 DEF PStep, P!ProphecyNext, End
      <4>. QED  BY <3>3, <4>1 DEF SNext, SEnd
    <3>. QED  BY <3>1, <3>2, <3>3
  <2>3. p \in [Msg -> Fate] /\ [Next]_v /\ [PStep(p)]_<<p, v>>
          => (p \in [Msg -> Fate])' /\ [SNext(p)]_<<S, out, p>>
    <3>1. [Next]_v /\ [PStep(p)]_<<p, v>>
            => (Next /\ PStep(p)) \/ UNCHANGED <<S, out, p>>
      BY DEF PStep, P!ProphecyNext
    <3>. QED  BY <2>2, <3>1
  <2>4. P!Prophecy(v, p) /\ Impl => Spec(p)
    BY <2>1, <2>3, PTL DEF P!Prophecy, PStep, Impl, Spec
  <2>. QED  BY <2>4, EEIntro
<1>4. (\EE p : P!Prophecy(v, p)) => (Impl => \EE f : Spec(f))
  BY <1>3, EEElim
<1>. QED  BY <1>1, <1>2, <1>4, PTL
=======================================================================
