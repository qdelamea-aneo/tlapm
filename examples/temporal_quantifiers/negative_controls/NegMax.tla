--------------------------------- MODULE NegMax ---------------------------------
(* Negative controls for MaxRefine: every theorem of this module is FALSE.     *)
(*   HistoryOnly   the best mapping without the stuttering variable: Store has *)
(*                 to happen together with Ask, which changes seen.            *)
(*   StutterOnly   the best mapping without the history variable: seen is      *)
(*                 rebuilt from m and x; the past is forgotten at Answer.      *)
(*   EarlyHistory  the mapping of MaxRefine, h being updated one step too soon *)
(*   NegativeCount a stuttering variable that starts at -1 does not exist.     *)
EXTENDS MaxRefine

THEOREM HistoryOnly ==
  ASSUME NEW VARIABLE m, NEW VARIABLE h, NEW VARIABLE a, NEW VARIABLE b,
         x \in Int, m \in h, h \subseteq Int, \A n \in h : n =< m,
         a = (IF turn = "server" THEN h \cup {x} ELSE h) /\ b = (turn = "server"),
         (a = (IF turn = "server" THEN h \cup {x} ELSE h) /\ b = (turn = "server"))',
         Low(m)!Next, H!HistA(vis, h)
  PROVE  High(a, b)!Next
BY NumInt DEF Low!Next, Low!Ask, Low!Answer, High!Next, High!Ask, High!Store, High!Answer,
              H!HistA, vis

StutterOnlyMap(m, s) == IF turn = "server" /\ s = 0 THEN {m, x} ELSE {m}
THEOREM StutterOnly ==
  ASSUME NEW VARIABLE m, NEW VARIABLE s, NEW VARIABLE a, NEW VARIABLE b,
         x \in Int, m \in Int, s \in {0, 1}, turn = "client" => s = 0,
         a = StutterOnlyMap(m, s) /\ b = storedBar(s),
         (a = StutterOnlyMap(m, s) /\ b = storedBar(s))',
         [Low(m)!Next]_<<x, turn, m>>, S!AfterA(vis, s)
  PROVE  High(a, b)!Next
BY NumInt DEF Low!Next, Low!Ask, Low!Answer, High!Next, High!Ask, High!Store, High!Answer,
              S!AfterA, vis, StutterOnlyMap, storedBar

THEOREM EarlyHistory ==
  ASSUME NEW VARIABLE m, NEW VARIABLE h, NEW VARIABLE s, NEW VARIABLE a, NEW VARIABLE b,
         x \in Int, m \in h, h \subseteq Int, \A n \in h : n =< m,
         s \in {0, 1}, turn = "client" => s = 0,
         a = seenBar(h, s) /\ b = storedBar(s), (a = seenBar(h, s) /\ b = storedBar(s))',
         Low(m)!Next, S!AfterA(vis, s),
         h' = IF turn' = "server" THEN h \cup {x'} ELSE h
  PROVE  High(a, b)!Next
BY NumInt DEF Low!Next, Low!Ask, Low!Answer, High!Next, High!Ask, High!Store, High!Answer,
              S!AfterA, vis, seenBar, storedBar

T == INSTANCE AuxStutterT WITH
       K0 <- LAMBDA u : -1, K <- LAMBDA u, w : IF w[2] = "server" THEN 1 ELSE 0
THEOREM NegativeCount == \EE s : T!CountDown(vis, s)
<1>1. T!Counts(vis) => \EE s : T!CountDown(vis, s)
  BY T!CountDownExists2, AAElim
<1>2. T!Counts0(vis) /\ T!CountsA(vis)
  BY DEF T!Counts0, T!CountsA
<1>. QED BY <1>1, <1>2, PTL DEF T!Counts
================================================================================
