------------------------------ MODULE SnapRefine ------------------------------
(* The snapshot algorithm of Afek et al. (simplified) is                       *)
(* linearizable: history, then an array of prophecies, then stuttering.        *)
(*                                                                             *)
(*   SnapAlgo   the algorithm: a reader reads the registers one by one, twice, *)
(*              until the two scans agree.  Hidden: imem, num, scan1, scan2.   *)
(*      |       SnapStep1: HISTORY variable h (the memory during each read)    *)
(*      v                                                                      *)
(*   SnapLate   the memory is one variable; a read returns one of the values   *)
(*              it had during the read, chosen at the end.                     *)
(*      |       SnapStep2: PROPHECY ARRAY p (which value will be chosen, one   *)
(*      v       prediction per reader), then STUTTERING variable q (the set of *)
(*              readers to linearize now)                                      *)
(*   SnapSpec   every operation takes effect in one step between its beginning *)
(*              and its end.  Hidden: mem, out, todo.                          *)
(*                                                                             *)
(* Only rd and wr, the interface of the readers and of the writers, are        *)
(* visible.  "Linearizable" means exactly this theorem: the behaviors of rd    *)
(* and wr allowed by the algorithm are allowed by SnapSpec.                    *)
(*                                                                             *)
(* The sets Readers, Writers and RegVals are arbitrary, also infinite.  The    *)
(* theorem is about safety only: the simplified algorithm may never end a      *)
(* read (nor does it in the paper).                                            *)
EXTENDS Integers, TLAPS
CONSTANTS Readers, Writers, RegVals, InitVal, Busy, Idle, NotRead

ASSUME Assump == /\ InitVal \in RegVals
                 /\ Busy \notin [Writers -> RegVals] /\ Idle \notin RegVals
                 /\ NotRead \notin RegVals \X Nat
VARIABLES rd, wr

One == INSTANCE SnapStep1
Two == INSTANCE SnapStep2

Algo(imem, num, scan1, scan2) == INSTANCE SnapAlgo
Lin(mem, out, todo)           == INSTANCE SnapSpec

THEOREM SnapshotIsLinearizable ==
  (\EE imem, num, scan1, scan2 : Algo(imem, num, scan1, scan2)!Spec)
    => \EE mem, out, todo : Lin(mem, out, todo)!Spec
<1>1. One!Params  BY Assump DEF One!Params, One!MemVals, One!Cells
<1>2. Two!Params
  BY Assump DEF Two!Params, Two!MemVals
<1>3. One!AlgoSpec => One!LateSpec  BY <1>1, One!AlgoImplementsLate
<1>4. Two!LateSpec => Two!LinSpec   BY <1>2, Two!LateImplementsLin
(* The two occurrences of SnapLate are the same formula *)
<1>5. One!LateSpec => Two!LateSpec
  <2>1. ASSUME NEW VARIABLE m, NEW VARIABLE s, NEW VARIABLE t
        PROVE  One!Late(m, s, t)!Spec => Two!LateSpec
    BY EEIntro
  <2>. QED BY <2>1, EEElim
<1>6. (\EE imem, num, scan1, scan2 : Algo(imem, num, scan1, scan2)!Spec) => One!AlgoSpec
  <2>1. ASSUME NEW VARIABLE m, NEW VARIABLE n, NEW VARIABLE s, NEW VARIABLE t
        PROVE  Algo(m, n, s, t)!Spec => One!AlgoSpec
    BY EEIntro
  <2>. QED BY <2>1, EEElim
<1>7. Two!LinSpec => \EE mem, out, todo : Lin(mem, out, todo)!Spec
  <2>1. ASSUME NEW VARIABLE m, NEW VARIABLE o, NEW VARIABLE t
        PROVE  Two!Lin(m, o, t)!Spec => \EE mem, out, todo : Lin(mem, out, todo)!Spec
    BY EEIntro
  <2>. QED BY <2>1, EEElim
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, PTL
================================================================================
