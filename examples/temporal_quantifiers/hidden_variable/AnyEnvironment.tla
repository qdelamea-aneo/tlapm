--------------------------- MODULE AnyEnvironment ---------------------------
(* \AA for "whatever the environment does".  An arbiter reads a request     *)
(* line e that belongs to its environment, and controls grant and n (the    *)
(* number of grants).                                                       *)
EXTENDS Naturals, TLAPS
VARIABLES grant, n

Serve(e) == e = TRUE /\ grant = FALSE /\ grant' = TRUE /\ n' = n + 1
Reset(e) == e = FALSE /\ grant = TRUE /\ grant' = FALSE /\ n' = n
vars == <<grant, n>>
Arbiter(e) == /\ grant = FALSE /\ n = 0
              /\ [][Serve(e) \/ Reset(e)]_vars
              /\ WF_vars(Serve(e))

(* assumption on the environment: a request is not withdrawn before the grant *)
Polite(e) == [][e = TRUE /\ grant = FALSE => e' = TRUE]_<<e, grant>>

Safe        == [](n \in Nat) /\ [][n' = n + 1]_n
Responds(e) == (e = TRUE) ~> (grant = TRUE)

(* safety: no assumption at all on e *)
THEOREM AnySafe == \AA e : Arbiter(e) => Safe
<1>1. ASSUME NEW VARIABLE d PROVE Arbiter(d) => Safe
  <2>1. n = 0 => n \in Nat  OBVIOUS
  <2>2. n \in Nat /\ [Serve(d) \/ Reset(d)]_vars => (n \in Nat)' /\ [n' = n + 1]_n
    BY DEF Serve, Reset, vars
  <2> QED BY <2>1, <2>2, PTL DEF Arbiter, Safe
<1> QED BY <1>1, AAIntro

(* liveness: for every polite environment *)
THEOREM AnyLive == \AA e : Polite(e) /\ Arbiter(e) => Responds(e)
<1>1. ASSUME NEW VARIABLE d PROVE Polite(d) /\ Arbiter(d) => Responds(d)
  <2>1. grant = FALSE => grant \in BOOLEAN  OBVIOUS
  <2>2. grant \in BOOLEAN /\ [Serve(d) \/ Reset(d)]_vars => (grant \in BOOLEAN)'
    BY DEF Serve, Reset, vars
  <2>3. d = TRUE /\ grant = FALSE => ENABLED <<Serve(d)>>_vars
    BY ExpandENABLED DEF Serve, vars
  <2>4. <<Serve(d)>>_vars => (grant = TRUE)'  BY DEF Serve
  <2>5. /\ d = TRUE /\ grant = FALSE
        /\ [d = TRUE /\ grant = FALSE => d' = TRUE]_<<d, grant>>
        /\ (grant \in BOOLEAN)'
        => (d = TRUE /\ grant = FALSE)' \/ (grant = TRUE)'
    OBVIOUS
  <2>6. grant \in BOOLEAN => grant = FALSE \/ grant = TRUE  OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, PTL
          DEF Polite, Arbiter, Responds
<1> QED BY <1>1, AAIntro

(* instantiation with a concrete environment: a button *)
VARIABLE btn
Press   == btn = FALSE /\ grant = FALSE /\ btn' = TRUE
Release == btn = TRUE /\ grant = TRUE /\ btn' = FALSE
Button  == btn = FALSE /\ [][Press \/ Release]_btn

THEOREM ButtonServed == Button /\ Arbiter(btn) => Safe /\ Responds(btn)
<1>1. Arbiter(btn) => Safe  BY AnySafe, AAElim
<1>2. Polite(btn) /\ Arbiter(btn) => Responds(btn)  BY AnyLive, AAElim
<1>3. Button => Polite(btn)
  <2>1. [Press \/ Release]_btn
          => [btn = TRUE /\ grant = FALSE => btn' = TRUE]_<<btn, grant>>
    BY DEF Press, Release
  <2> QED BY <2>1, PTL DEF Button, Polite
<1> QED BY <1>1, <1>2, <1>3, PTL

(* the environment hidden: from \AA to \EE by duality *)
THEOREM HiddenEnv == (\EE e : Arbiter(e)) => Safe
<1>1. ASSUME NEW VARIABLE d PROVE Arbiter(d) => Safe  BY AnySafe, AAElim
<1> QED BY <1>1, EEElim
=============================================================================
