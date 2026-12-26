------------------------------ MODULE Visible ------------------------------
(* Using a specification with a hidden variable: visible consequences of    *)
(* FIFO (rule EEElim), and the duality between \EE and \AA on it.           *)
EXTENDS TwoStageFIFO

USE DEF High!InChan!TypeInvariant, High!InChan!Init, High!InChan!Send,
        High!InChan!Rcv, High!OutChan!TypeInvariant, High!OutChan!Init,
        High!OutChan!Send, High!OutChan!Rcv

(* A property of the channels only.  Its proof needs the hidden queue.      *)
VisibleType == in \in Chan /\ out \in Chan

LEMMA HighInv ==
  ASSUME NEW VARIABLE q
  PROVE  High(q)!Spec => [](VisibleType /\ q \in Seq(Message))
<1> DEFINE Inv == VisibleType /\ q \in Seq(Message)
<1>1. High(q)!Init => Inv
  BY DEF High!Init, VisibleType, Chan
<1>2. Inv /\ [High(q)!Next]_(High(q)!vars) => Inv'
  <2> SUFFICES ASSUME Inv, [High(q)!Next]_(High(q)!vars) PROVE Inv'
    OBVIOUS
  <2> USE DEF VisibleType, Chan
  <2>1. ASSUME NEW msg \in Message, High(q)!SSend(msg) PROVE Inv'
    BY <2>1 DEF High!SSend
  <2>2. CASE High(q)!BufRcv   BY <2>2 DEF High!BufRcv
  <2>3. CASE High(q)!BufSend  BY <2>3 DEF High!BufSend
  <2>4. CASE High(q)!RRcv     BY <2>4 DEF High!RRcv
  <2>5. CASE UNCHANGED High(q)!vars  BY <2>5 DEF High!vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF High!Next
<1> QED BY <1>1, <1>2, PTL DEF High!Spec

THEOREM FIFOType == FIFO => []VisibleType
<1>1. ASSUME NEW VARIABLE q PROVE High(q)!Spec => []VisibleType
  BY HighInv, PTL
<1>2. (\EE q : High(q)!Spec) => []VisibleType  BY <1>1, EEElim
<1> QED BY <1>2, PTL DEF FIFO

(* inherited by the implementation, with no new invariant                   *)
COROLLARY TwoStage => []VisibleType
BY FIFOType, TwoStageImplementsFIFO, PTL

(* \AA q : Inner(q) => P  is the same as  (\EE q : Inner(q)) => P           *)
THEOREM AllVersusExists ==
  (\AA q : High(q)!Spec => []VisibleType) <=> (FIFO => []VisibleType)
<1>1. ASSUME \AA q : High(q)!Spec => []VisibleType, \EE q : High(q)!Spec
      PROVE  []VisibleType
  <2>1. ASSUME NEW VARIABLE r PROVE High(r)!Spec => []VisibleType
    BY <1>1, AAElim
  <2> QED BY <1>1, <2>1, EEElim
<1>2. ASSUME FIFO => []VisibleType
      PROVE  \AA q : High(q)!Spec => []VisibleType
  <2>1. ASSUME NEW VARIABLE r PROVE High(r)!Spec => []VisibleType
    <3>1. High(r)!Spec => FIFO  BY EEIntro
    <3> QED BY <3>1, <1>2, PTL
  <2> QED BY <2>1, AAIntro
<1> QED BY <1>1, <1>2, PTL DEF FIFO

(* duality, both directions                                                 *)
THEOREM Duality == (\AA q : ~High(q)!Spec) <=> ~(\EE q : High(q)!Spec)
<1>1. ASSUME \AA q : ~High(q)!Spec, \EE q : High(q)!Spec PROVE FALSE
  <2>1. ASSUME NEW VARIABLE r PROVE ~High(r)!Spec  BY <1>1, AAElim
  <2>2. ASSUME NEW VARIABLE r PROVE High(r)!Spec => FALSE  BY <2>1, PTL
  <2> QED BY <1>1, <2>2, EEElim
<1>2. ASSUME ~(\EE q : High(q)!Spec) PROVE \AA q : ~High(q)!Spec
  <2>1. ASSUME NEW VARIABLE r PROVE ~High(r)!Spec
    <3>1. High(r)!Spec => \EE q : High(q)!Spec  BY EEIntro
    <3> QED BY <3>1, <1>2, PTL
  <2> QED BY <2>1, AAIntro
<1> QED BY <1>1, <1>2, PTL

(* the other dual: \EE q : F  from  ~\AA q : ~F                             *)
THEOREM Duality2 == (\EE q : High(q)!Spec) <=> ~(\AA q : ~High(q)!Spec)
BY Duality, PTL
=============================================================================
