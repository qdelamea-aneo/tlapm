------------------------------- MODULE MaxRefine -------------------------------
(* EXAMPLE 1.  A history variable and a stuttering variable in one proof.      *)
(*                                                                             *)
(*     (\EE m : Low(m)!Spec)  =>  \EE seen, stored : High(seen, stored)!Spec   *)
(*                                                                             *)
(* What is hidden: in MaxLow the maximum m, in MaxHigh the set of all numbers  *)
(* received and a flag.  To prove the implication we must produce values for   *)
(* seen and stored along every behavior of MaxLow.  No function of the state   *)
(* (x, turn, m) will do, for two independent reasons:                          *)
(*                                                                             *)
(*  1. The past is lost.  After the requests 3, 5 and after the requests 4, 5  *)
(*     MaxLow is in the same state, but seen is {0,3,5} or {0,4,5}.            *)
(*     A HISTORY variable h remembers the numbers received.                    *)
(*  2. A step is missing.  MaxLow makes two steps per request and MaxHigh      *)
(*     three; its step Store changes nothing visible, but it must exist: Ask   *)
(*     does not change seen, and Answer requires stored = TRUE.                *)
(*     A STUTTERING variable s inserts one step after every Ask: s becomes 1,  *)
(*     then 0, before x and turn may change again.                             *)
(*                                                                             *)
(* Neither is enough alone: h inserts no step, and s remembers nothing.  See   *)
(* NegMax.tla for the two failed proofs, and nomap_max.py for an exhaustive    *)
(* search that finds no refinement mapping with only one of the two.           *)
(*                                                                             *)
(* h and s are not added to the specification one after the other, as in the   *)
(* papers.  The library says that they exist for ANY behavior of the visible   *)
(* pair <<x, turn>>:                                                           *)
(*     \EE h : H!Hist(vis, h)     h' = h, plus x when the server is on *)
(*     \EE s : S!CountDown(vis, s)                                     *)
(* so each comes from a closed theorem, and they can be used in any order.     *)
EXTENDS Integers, TLAPS
CONSTANT Num
ASSUME NumInt == Num \subseteq Int
VARIABLES x, turn

Low(m)             == INSTANCE MaxLow
High(seen, stored) == INSTANCE MaxHigh

vis == <<x, turn>>

(* u and w are the values of <<x, turn>> before and after a step *)
H == INSTANCE AuxHistoryT WITH
       F <- LAMBDA u : {0},
       G <- LAMBDA u, w, h : IF u[2] = "server" THEN h \cup {u[1]} ELSE h
S == INSTANCE AuxStutterT WITH
       K0 <- LAMBDA u : 0,
       K  <- LAMBDA u, w : IF w[2] = "server" THEN 1 ELSE 0

(* The refinement mapping.  h gets x at the step Answer, one step later than   *)
(* seen: between Store and Answer, seen is h with x.                           *)
storedBar(s)  == turn = "server" /\ s = 0
seenBar(h, s) == IF storedBar(s) THEN h \cup {x} ELSE h
--------------------------------------------------------------------------------
LEMMA HistoryExists == \EE h : H!Hist(vis, h)
BY H!History2, AAElim

LEMMA StutterExists == \EE s : S!CountDown(vis, s)
<1>1. S!Counts(vis) => \EE s : S!CountDown(vis, s)
  BY S!CountDownExists2, AAElim
<1>2. S!Counts0(vis) /\ S!CountsA(vis)
  BY DEF S!Counts0, S!CountsA
<1>. QED BY <1>1, <1>2, PTL DEF S!Counts

LEMMA Refinement ==
  ASSUME NEW VARIABLE m, NEW VARIABLE h, NEW VARIABLE s,
         NEW VARIABLE a, NEW VARIABLE b
  PROVE  /\ Low(m)!Spec /\ H!Hist(vis, h) /\ S!CountDown(vis, s)
         /\ [](a = seenBar(h, s)) /\ [](b = storedBar(s))
         => High(a, b)!Spec
<1>. DEFINE Inv == /\ x \in Int /\ turn \in {"client", "server"}
                   /\ h \subseteq Int /\ m \in h /\ \A n \in h : n =< m
                   /\ s \in {0, 1} /\ (turn = "client" => s = 0)
            Map == a = seenBar(h, s) /\ b = storedBar(s)
<1>1. Low(m)!Init /\ h = {0} /\ s = 0 => Inv  BY DEF Low!Init
<1>2. /\ Inv /\ [Low(m)!Next]_<<x, turn, m>>
      /\ [H!HistA(vis, h)]_<<h, vis>> /\ [S!AfterA(vis, s)]_<<s, vis>>
      => Inv'
  BY NumInt DEF Low!Next, Low!Ask, Low!Answer, H!HistA, S!AfterA, vis
<1>3. Low(m)!Init /\ h = {0} /\ s = 0 /\ Map => High(a, b)!Init
  BY DEF Low!Init, High!Init, seenBar, storedBar
<1>4. /\ Inv /\ [Low(m)!Next]_<<x, turn, m>> /\ Map /\ Map'
      /\ [H!HistA(vis, h)]_<<h, vis>> /\ [S!AfterA(vis, s)]_<<s, vis>>
      => [High(a, b)!Next]_<<x, turn, a, b>>
  <2>1. SUFFICES ASSUME Inv, [Low(m)!Next]_<<x, turn, m>>, Map, Map',
                        [H!HistA(vis, h)]_<<h, vis>>, [S!AfterA(vis, s)]_<<s, vis>>
                 PROVE  [High(a, b)!Next]_<<x, turn, a, b>>
    OBVIOUS
  <2>2. CASE Low(m)!Ask                              \* Ask: seen, stored are unchanged
    <3>1. High(a, b)!Ask
      BY <2>1, <2>2 DEF Low!Ask, High!Ask, H!HistA, S!AfterA, vis, seenBar, storedBar
    <3>. QED BY <3>1 DEF High!Next
  <2>3. CASE Low(m)!Answer                           \* Answer: x' is the maximum of h, x
    <3>1. High(a, b)!Answer
      BY <2>1, <2>3 DEF Low!Answer, High!Answer, H!HistA, S!AfterA, vis, seenBar, storedBar
    <3>. QED BY <3>1 DEF High!Next
  <2>4. CASE UNCHANGED <<x, turn, m>>
    <3>1. CASE s' # s                                \* the inserted step is Store
      <4>1. High(a, b)!Store
        BY <2>1, <2>4, <3>1 DEF High!Store, H!HistA, S!AfterA, vis, seenBar, storedBar
      <4>. QED BY <4>1 DEF High!Next
    <3>2. CASE s' = s
      BY <2>1, <2>4, <3>2 DEF H!HistA, vis, seenBar, storedBar
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2, <2>3, <2>4 DEF Low!Next
<1>5. H!Hist(vis, h) => h = {0} /\ [][H!HistA(vis, h)]_<<h, vis>>
  BY PTL DEF H!Hist, H!HistA
<1>6. S!CountDown(vis, s) => s = 0 /\ [][S!AfterA(vis, s)]_<<s, vis>>
  BY PTL DEF S!CountDown, S!Start
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PTL DEF Low!Spec, High!Spec
--------------------------------------------------------------------------------
THEOREM Implements ==
  (\EE m : Low(m)!Spec) => \EE seen, stored : High(seen, stored)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE m, Low(m)!Spec
               PROVE  \EE seen, stored : High(seen, stored)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!Hist(vis, h)
               PROVE  \EE seen, stored : High(seen, stored)!Spec
  BY HistoryExists, EEElim
<1>3. SUFFICES ASSUME NEW VARIABLE s, S!CountDown(vis, s)
               PROVE  \EE seen, stored : High(seen, stored)!Spec
  BY StutterExists, EEElim
<1>4. ASSUME NEW VARIABLE a, NEW VARIABLE b
      PROVE  [](a = seenBar(h, s)) /\ [](b = storedBar(s)) => High(a, b)!Spec
  BY <1>1, <1>2, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
================================================================================
