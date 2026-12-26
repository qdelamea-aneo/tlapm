-------------------------- MODULE AuxInsert_proofs --------------------------
(* The proof of the theorem of module AuxInsert, from the axioms TRACE and *)
(* INSERT.                                                                 *)
EXTENDS AuxInsert

(* INSERT gives a variable s that counts down Number + 1 steps after every *)
(* step of the behavior.  The variable that we need is q, the number of    *)
(* steps that remain until s = 0; a step of the original behavior that     *)
(* leaves x unchanged restarts s, but not q.                               *)
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : u[2] - 1,
       Update <- LAMBDA u, w, q : IF u[2] = 0
                                    THEN IF w[1] = u[1] THEN 0 ELSE w[2] - 1
                                    ELSE IF q = 0 THEN 0 ELSE q - 1

LEMMA StepsOf ==
  ASSUME NEW VARIABLE x PROVE \EE c, t, s : Steps(x, c, t, s)
<1>1. \EE c, t : Trace(x, c, t)  BY TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(x, c, t) => \EE a, b, d : Steps(x, a, b, d)
  <2>. DEFINE k == Number(t, c) + 1
  <2>1. \EE s : Insert(<<x, c, t>>, k, s)
    <3>1. k \in Nat \ {0}  BY DEF Number
    <3>2. [](k \in Nat \ {0}) => \EE s : Insert(<<x, c, t>>, k, s)
      BY InsertExists, AAElim
    <3>. QED BY <3>1, <3>2, PTL
  <2>2. ASSUME NEW VARIABLE s
        PROVE  Insert(<<x, c, t>>, k, s) => (Trace(x, c, t) => \EE a, b, d : Steps(x, a, b, d))
    <3>1. \EE q : H!History(<<x, s>>, q)  BY H!HistoryExists, AAElim
    <3>2. ASSUME NEW VARIABLE q
          PROVE  H!History(<<x, s>>, q) => (Insert(<<x, c, t>>, k, s)
                   => (Trace(x, c, t) => \EE a, b, d : Steps(x, a, b, d)))
      <4>. DEFINE T == [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
                  J == [IF s = 0 THEN s' = k'
                                 ELSE <<x, c, t>>' = <<x, c, t>> /\ s' = s - 1
                       ]_<<s, <<x, c, t>>>>
                  Q == [H!HistoryNext(<<x, s>>, q)]_<<q, <<x, s>>>>
                  Inv == s \in Nat /\ q \in Nat /\ (q = 0 \/ q = s - 1) /\ (s = 0 => q = 0)
      <4>1. c = 0 /\ s = k /\ H!HistoryInit(<<x, s>>, q) => Inv /\ StepsInit(t, q)
        BY DEF Number, StepsInit, H!HistoryInit
      <4>2. Inv /\ T /\ J /\ Q => Inv'
        BY DEF Number, H!HistoryNext
      <4>3. Inv /\ T /\ J /\ Q => [StepsNext(x, c, t, q)]_<<q, x>>
        BY DEF Number, StepsNext, H!HistoryNext
      <4>4. Inv => q \in Nat /\ (s = 0 => q = 0)  OBVIOUS
      <4>5. H!History(<<x, s>>, q) /\ Insert(<<x, c, t>>, k, s) /\ Trace(x, c, t)
              => Steps(x, c, t, q)
        <5>. HIDE DEF Inv
        <5>. QED BY <4>1, <4>2, <4>3, <4>4, PTL DEF Insert, Trace, Steps, H!History
      <4>. QED BY <4>5, EEIntro
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, <1>2, EEElim

THEOREM StepsExist_proved == \AA x : \EE c, t, s : Steps(x, c, t, s)
BY StepsOf, AAIntro
=============================================================================
