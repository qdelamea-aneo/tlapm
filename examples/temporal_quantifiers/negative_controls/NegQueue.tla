----------------------------- MODULE NegQueue ------------------------------
(* FALSE statements about module QueueLog.  Every theorem below must FAIL,  *)
(* at the step marked FAILS.  All other steps are proved, except two marked *)
(* OMITTED that are irrelevant to what is tested.                           *)
EXTENDS QueueLog

----------------------------------------------------------------------------
(* N1. A "history" variable that constrains the visible steps: at most two  *)
(* values can be sent.  Counter-model: send three values.                   *)
NextB(q,h) == \/ Q(q)!Send /\ h' = Append(h, in') /\ Len(h) < 2
              \/ Q(q)!Deliver /\ h' = h
SpecB(q,h) == /\ Q(q)!Init /\ h = <<>>
              /\ [][NextB(q,h)]_<<Q(q)!vars, h>>
              /\ Q(q)!Fair
THEOREM N1a == ASSUME NEW VARIABLE q PROVE Q(q)!Spec => \EE h : SpecB(q,h)
<1>1. \EE h : Rec(q,h)  BY H!HistoryExists, AAElim DEF Rec
<1>2. ASSUME NEW VARIABLE g PROVE Q(q)!Spec /\ Rec(q,g) => SpecB(q,g)
  <2>1. [Q(q)!Next]_(Q(q)!vars)
        /\ [H!HistoryNext(Q(q)!vars, g)]_<<g, Q(q)!vars>>
        => [NextB(q,g)]_<<Q(q)!vars, g>>
    BY DEF Q!Next, NextB, Q!Send, Q!Deliver, Q!vars, H!HistoryNext       (* FAILS *)
  <2>. QED BY <2>1, PTL DEF Q!Spec, Rec, H!History, H!HistoryInit, SpecB
<1>3. ASSUME NEW VARIABLE g, Q(q)!Spec, Rec(q,g) PROVE \EE h : SpecB(q,h)
  <2>1. SpecB(q,g)  BY <1>2, <1>3, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, <1>3, EEElim

(* The same constraint put directly into the formula of the variable.       *)
THEOREM N1b == ASSUME NEW VARIABLE q
  PROVE \EE h : /\ h = <<>>
                /\ [][/\ Q(q)!vars' # Q(q)!vars
                      /\ Len(h) < 2
                      /\ h' = IF q' = Append(q, in')
                                 THEN Append(h, in') ELSE h]_<<h, Q(q)!vars>>
BY H!HistoryExists, AAElim                        (* FAILS *)
(* An update that has no solution: h' = Append(h', in').                    *)
THEOREM N1c == ASSUME NEW VARIABLE q
  PROVE \EE h : /\ h = <<>>
                /\ [][/\ Q(q)!vars' # Q(q)!vars
                      /\ h' = Append(h', in')]_<<h, Q(q)!vars>>
BY H!HistoryExists, AAElim                        (* FAILS *)
----------------------------------------------------------------------------
(* N2. Wrong refinement mappings.                                           *)
(* pos <- Len(h): a value counts as delivered when it is sent.              *)
THEOREM N2a == ASSUME NEW VARIABLE q, NEW VARIABLE h PROVE SpecH(q,h) => \EE log, pos : L(log,pos)!Spec
<1>1. ASSUME NEW VARIABLE log, NEW VARIABLE pos
      PROVE  SpecH(q,h) /\ [](log = h) /\ [](pos = Len(h)) => L(log,pos)!Spec
  <2>1. Q(q)!Init /\ h = <<>> /\ log = h /\ pos = Len(h) => L(log,pos)!Init  BY DEF Q!Init, L!Init
  <2>2. /\ Inv(q,h) /\ log = h /\ (log = h)' /\ pos = Len(h) /\ (pos = Len(h))'
        /\ [NextH(q,h)]_<<Q(q)!vars, h>> => [L(log,pos)!Next]_(L(log,pos)!vars)
    BY DEF Inv, TypeOK, NextH, Q!Send, Q!Deliver, Q!vars, L!Next, L!Send, L!Deliver, L!vars  (* FAILS *)
  <2>3. SpecH(q,h) /\ [](log = h) /\ [](pos = Len(h)) => L(log,pos)!Fair  OMITTED \* not the point here
  <2>. QED BY <2>1, <2>2, <2>3, InvH, PTL DEF SpecH, L!Spec
<1>. QED BY <1>1, EEIntro
(* without a history variable: log <- q, pos <- 0.                          *)
THEOREM N2b == ASSUME NEW VARIABLE q, NEW VARIABLE log, NEW VARIABLE pos
  PROVE  /\ q \in Seq(Data) /\ log = q /\ (log = q)' /\ pos = 0 /\ (pos = 0)'
         /\ [Q(q)!Next]_(Q(q)!vars) => [L(log,pos)!Next]_(L(log,pos)!vars)
BY DEF Q!Next, Q!Send, Q!Deliver, Q!vars, L!Next, L!Send, L!Deliver, L!vars  (* FAILS *)
----------------------------------------------------------------------------
(* N3. A property that mentions the hidden variable, about a variable q of  *)
(* the context: nothing relates it to the hidden one.                       *)
LEMMA QType == ASSUME NEW VARIABLE q PROVE Q(q)!Spec => [](q \in Seq(Data))
<1>1. Q(q)!Init => q \in Seq(Data)  BY DEF Q!Init
<1>2. q \in Seq(Data) /\ [Q(q)!Next]_(Q(q)!vars) => (q \in Seq(Data))'
  BY DEF Q!Next, Q!Send, Q!Deliver, Q!vars
<1>. QED BY <1>1, <1>2, PTL DEF Q!Spec
THEOREM N3a == ASSUME NEW VARIABLE q PROVE (\EE r : Q(r)!Spec) => [](q \in Seq(Data))
BY QType, EEElim                                  (* FAILS *)
THEOREM N3b == ASSUME NEW VARIABLE q PROVE (\EE r : Q(r)!Spec) => [](q \in Seq(Data))
<1>1. ASSUME NEW VARIABLE r PROVE Q(r)!Spec => [](q \in Seq(Data))
  BY QType, PTL                                   (* FAILS *)
<1>. QED BY <1>1, EEElim
----------------------------------------------------------------------------
(* N4. Hiding in the wrong direction.                                       *)
THEOREM N4a == ASSUME NEW VARIABLE q PROVE (\EE r : Q(r)!Spec) => Q(q)!Spec
<1>1. ASSUME NEW VARIABLE r PROVE Q(r)!Spec => Q(q)!Spec
  BY PTL                                          (* FAILS *)
<1>. QED BY <1>1, EEElim
THEOREM N4b == ASSUME NEW VARIABLE q, NEW VARIABLE h PROVE Q(q)!Spec => SpecH(q,h)
<1>1. Q(q)!Spec => \EE g : SpecH(q,g)  BY AddHistory, PTL
<1>2. ASSUME NEW VARIABLE g PROVE SpecH(q,g) => SpecH(q,h)
  OBVIOUS                                         (* FAILS *)
<1>. QED BY <1>1, <1>2, EEElim
THEOREM N4c == ASSUME NEW VARIABLE q PROVE (\EE r : Q(r)!Spec) => \AA r : Q(r)!Spec
<1>1. ASSUME NEW VARIABLE r PROVE (\EE s : Q(s)!Spec) => Q(r)!Spec
  BY EEElim                                       (* FAILS *)
<1>. QED BY <1>1, AAIntro
(* The high-level specification with its variables shown does not follow.   *)
THEOREM N4d == ASSUME NEW VARIABLE q, NEW VARIABLE log, NEW VARIABLE pos
               PROVE  Q(q)!Spec => L(log,pos)!Spec
<1>1. (\EE r : Q(r)!Spec) => \EE lg, ps : L(lg,ps)!Spec  BY Refines
<1>2. ASSUME Q(q)!Spec PROVE \EE r : Q(r)!Spec  BY <1>2, EEIntro
<1>. QED BY <1>1, <1>2, PTL                       (* FAILS *)
----------------------------------------------------------------------------
(* N5. Fairness of the high level without fairness of the low level.        *)
THEOREM N5 == ASSUME NEW VARIABLE q, NEW VARIABLE h, NEW VARIABLE log, NEW VARIABLE pos
  PROVE  /\ Q(q)!Init /\ h = <<>> /\ [][NextH(q,h)]_<<Q(q)!vars, h>>
         /\ [](log = h) /\ [](pos = posbar(q,h)) => L(log,pos)!Fair
BY InvH, Ref, PTL DEF SpecH, L!Spec, Q!Fair, L!Fair   (* FAILS *)
----------------------------------------------------------------------------
(* N6. EE-elimination under an assumption about the current step.           *)
THEOREM N6 == ASSUME NEW VARIABLE q, Q(q)!Spec, in' # in PROVE FALSE
<1>1. \EE h : SpecH(q,h)  BY AddHistory, PTL
<1>2. ASSUME NEW VARIABLE h, SpecH(q,h) PROVE FALSE  OMITTED \* only the QED step is tested
<1>. QED BY <1>1, <1>2, EEElim                    (* FAILS *)
=============================================================================
