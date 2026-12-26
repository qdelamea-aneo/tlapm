------------------------------- MODULE DiskRefine -------------------------------
(* EXAMPLE 4.  A register replicated on two disks, with crashes, implements a  *)
(* crash-safe register: prophecy, stuttering, and fairness.                    *)
(*                                                                             *)
(*     (\EE d1, d2, ok, pc : Low(d1, d2, ok, pc)!Spec)                         *)
(*         =>  \EE reg, did : High(reg, did)!Spec                              *)
(*                                                                             *)
(* Hidden below: the two disks, the state of disk 1, the program counter.      *)
(* Hidden above: the register, and whether the current request has taken       *)
(* effect.                                                                     *)
(*                                                                             *)
(*  1. The moment when a write takes effect depends on the future.  Between    *)
(*     the two copies, disk 1 has the new value and disk 2 the old one.  If    *)
(*     the system crashes there, DiskHigh wants to know at once which of the   *)
(*     two values the register has.  But a read made after the repair returns  *)
(*     the new value if disk 1 lives until the repair, and the old value if    *)
(*     disk 1 breaks before.  No function of the past can tell.  The PROPHECY  *)
(*     variable p predicts, each time the two disks differ, whether disk 1     *)
(*     still works when the difference ends (by the second copy, by a repair   *)
(*     or by the failure of disk 1).  The register is disk 1 if it works and   *)
(*     is predicted to survive, and disk 2 otherwise.                          *)
(*  2. In DiskLow a read is answered in one step; in DiskHigh it takes effect  *)
(*     in a step of its own.  The STUTTERING variable s inserts one step after *)
(*     every read request.  A write needs no additional step: Copy1 or Copy2   *)
(*     is Do, according to the prediction.                                     *)
(* nomap_disk.py finds no refinement mapping with only one of the two.         *)
(*                                                                             *)
(* The two auxiliary variables follow the tuple of all variables of DiskLow.   *)
(*                                                                             *)
(* DiskHigh has a fairness condition, hence an ENABLED.  An expression cannot  *)
(* replace reg inside ENABLED: ENABLED speaks of the values that reg' could    *)
(* have.  Therefore the refinement is proved for two new variables reg and did *)
(* that are always equal to regBar and didBar (last step of Implements).       *)
EXTENDS Integers, TLAPS
CONSTANTS Val, InitVal, Unknown
VARIABLES st, arg, ans

Low(d1, d2, ok, pc) == INSTANCE DiskLow
High(reg, did)      == INSTANCE DiskHigh
all(d1, d2, ok, pc) == <<st, arg, ans, d1, d2, ok, pc>>
LowSpec  == \EE d1, d2, ok, pc : Low(d1, d2, ok, pc)!Spec
HighSpec == \EE reg, did : High(reg, did)!Spec

(* u, w: values of the tuple all(d1, d2, ok, pc), before and after a step *)
Split(u) == u[6] = TRUE /\ u[4] # u[5]                 \* disk 1 works, the disks differ
P == INSTANCE AuxProphecy WITH
       Values <- BOOLEAN,
       Uses   <- LAMBDA u, w : Split(u) /\ ~Split(w),
       Good   <- LAMBDA i, u, w : w[6] = i
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 0,
       Count     <- LAMBDA u, w : IF w[1] = "read" /\ u[1] # "read" THEN 1 ELSE 0

(* The refinement mapping *)
regBar(d1, d2, ok, p) == IF ok /\ p THEN d1 ELSE d2
didBar(d2, ok, pc, p, s) ==
  IF st = "read" THEN s = 0
  ELSE st = "write" /\ (pc = "ack" \/ (pc = "copy2" /\ ((ok /\ p) \/ d2 = arg)))
--------------------------------------------------------------------------------
Inv(d1, d2, ok, pc, p, s) ==
  /\ st \in {"idle", "write", "read", "down"} /\ pc \in {"copy1", "copy2", "ack"}
  /\ ok \in BOOLEAN /\ p \in BOOLEAN /\ s \in {0, 1} /\ (s = 1 => st = "read")
  /\ pc # "copy1" => st = "write"
  /\ ok /\ st # "down" /\ pc = "copy1" => d1 = d2
  /\ ok /\ pc = "copy2" => d1 = arg
  /\ pc = "ack" => d2 = arg /\ (ok => d1 = arg)

(* A step of all the variables together *)
Joint(d1, d2, ok, pc, p, s, reg, did) ==
  /\ [Low(d1, d2, ok, pc)!Next]_(Low(d1, d2, ok, pc)!vars)
  /\ [P!ProphecyNext(all(d1, d2, ok, pc), p)]_<<p, all(d1, d2, ok, pc)>>
  /\ [S!AfterNext(all(d1, d2, ok, pc), s)]_<<s, all(d1, d2, ok, pc)>>
  /\ reg = regBar(d1, d2, ok, p) /\ (reg = regBar(d1, d2, ok, p))'
  /\ did = didBar(d2, ok, pc, p, s) /\ (did = didBar(d2, ok, pc, p, s))'

HighWork(reg, did)       == High(reg, did)!Work /\ High(reg, did)!vars' # High(reg, did)!vars
LowWork(d1, d2, ok, pc)  == Low(d1, d2, ok, pc)!Work

(* As long as a request or a repair is pending, every Work step of DiskLow is a Work *)
(* step of DiskHigh or brings the write nearer to its end.                           *)
At(pc, c) == st = "write" /\ pc = c
Progress(d1, d2, ok, pc, HW) ==
  LET LW == LowWork(d1, d2, ok, pc)
  IN  /\ st = "down"     => HW \/ (~LW /\ (st = "down")')
      /\ st = "read"     => HW \/ (~LW /\ (st = "read" \/ st = "down")')
      /\ At(pc, "ack")   => HW \/ (~LW /\ (At(pc, "ack") \/ st = "down")')
      /\ At(pc, "copy2") => HW \/ At(pc, "ack")' \/ (~LW /\ (At(pc, "copy2") \/ st = "down")')
      /\ At(pc, "copy1") => HW \/ At(pc, "copy2")' \/ (~LW /\ (At(pc, "copy1") \/ st = "down")')

LEMMA Step ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE p, NEW VARIABLE s,
         NEW VARIABLE reg, NEW VARIABLE did
  PROVE  Inv(d1, d2, ok, pc, p, s) /\ Joint(d1, d2, ok, pc, p, s, reg, did)
         => /\ Inv(d1, d2, ok, pc, p, s)'
            /\ [High(reg, did)!Next]_(High(reg, did)!vars)
            /\ Progress(d1, d2, ok, pc, HighWork(reg, did))
<1>. SUFFICES ASSUME Inv(d1, d2, ok, pc, p, s), Joint(d1, d2, ok, pc, p, s, reg, did)
              PROVE  /\ Inv(d1, d2, ok, pc, p, s)'
                     /\ [High(reg, did)!Next]_(High(reg, did)!vars)
                     /\ Progress(d1, d2, ok, pc, HighWork(reg, did))
  OBVIOUS
<1>. DEFINE L == Low(d1, d2, ok, pc)!Next
            G == /\ Inv(d1, d2, ok, pc, p, s)'
                 /\ [High(reg, did)!Next]_(High(reg, did)!vars)
                 /\ \/ HighWork(reg, did)
                    \/ /\ ~LowWork(d1, d2, ok, pc)
                       /\ st # "idle" => st' = "down" \/ (st' = st /\ pc' = pc)
                    \/ st = "write" /\ st' = "write" /\ pc = "copy1" /\ pc' = "copy2"
                    \/ st = "write" /\ st' = "write" /\ pc = "copy2" /\ pc' = "ack"
<1>. USE DEF Inv, regBar, didBar, Split
(* Either s ticks and nothing else moves, or s = 0 and the prediction is used or kept *)
<1>1. \/ UNCHANGED <<st, arg, ans, d1, d2, ok, pc, p, s>>
      \/ s = 1 /\ s' = 0 /\ UNCHANGED <<st, arg, ans, d1, d2, ok, pc, p>>
      \/ /\ s = 0 /\ s' = (IF st' = "read" /\ st # "read" THEN 1 ELSE 0) /\ L
         /\ IF ok /\ d1 # d2 /\ ~(ok' /\ d1' # d2') THEN ok' = p /\ p' \in BOOLEAN ELSE p' = p
  <2>. DEFINE z == all(d1, d2, ok, pc)
  <2>1. z = <<st, arg, ans, d1, d2, ok, pc>>  BY DEF all
  <2>2. CASE z' = z
    <3>1. UNCHANGED <<st, arg, ans, d1, d2, ok, pc>>  BY <2>2 DEF all
    <3>2. p' = p  BY <2>2 DEF Joint, P!ProphecyNext
    <3>3. s' = s \/ (s # 0 /\ s' = s - 1)  BY <2>2 DEF Joint, S!AfterNext
    <3>. QED BY <3>1, <3>2, <3>3
  <2>3. CASE z' # z
    <3>1. L  BY <2>3 DEF Joint, Low!vars, all
    <3>2. s = 0 /\ s' = (IF st' = "read" /\ st # "read" THEN 1 ELSE 0)
      BY <2>3 DEF Joint, S!AfterNext, all
    <3>3. IF ok /\ d1 # d2 /\ ~(ok' /\ d1' # d2') THEN ok' = p /\ p' \in BOOLEAN ELSE p' = p
      <4>1. ok' \in BOOLEAN
        BY <3>1 DEF Low!Next, Low!AskWrite, Low!AskRead, Low!Break, Low!Crash, Low!Work,
                    Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead, Low!Repair
      <4>2. IF Split(z) /\ ~Split(z') THEN z'[6] = p /\ p' \in BOOLEAN ELSE p' = p
        BY <2>3 DEF Joint, P!ProphecyNext
      <4>3. z[6] = ok /\ z[4] = d1 /\ z[5] = d2 /\ z'[6] = ok' /\ z'[4] = d1' /\ z'[5] = d2'
        BY DEF all
      <4>. QED BY <4>1, <4>2, <4>3
    <3>. QED BY <3>1, <3>2, <3>3
  <2>. QED BY <2>2, <2>3
<1>2. /\ reg = regBar(d1, d2, ok, p) /\ reg' = regBar(d1, d2, ok, p)'
      /\ did = didBar(d2, ok, pc, p, s) /\ did' = didBar(d2, ok, pc, p, s)'
  BY DEF Joint
<1>. USE DEF High!Next, High!Work, High!vars, HighWork, LowWork, Low!Work
<1>3. ASSUME UNCHANGED <<st, arg, ans, d1, d2, ok, pc, p, s>>  PROVE G
  <2>1. Inv(d1, d2, ok, pc, p, s)' /\ reg' = reg /\ did' = did  BY <1>2, <1>3
  <2>2. ~LowWork(d1, d2, ok, pc)
    BY <1>3 DEF Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead, Low!Repair
  <2>. QED BY <1>3, <2>1, <2>2
<1>4. ASSUME s = 1, s' = 0, UNCHANGED <<st, arg, ans, d1, d2, ok, pc, p>>  PROVE G
                                                             \* Do, for a read
  <2>1. High(reg, did)!Do  BY <1>2, <1>4 DEF High!Do
  <2>. QED BY <1>4, <2>1 DEF High!Do
<1>. DEFINE A == /\ s = 0 /\ s' = (IF st' = "read" /\ st # "read" THEN 1 ELSE 0)
                 /\ IF ok /\ d1 # d2 /\ ~(ok' /\ d1' # d2') THEN ok' = p /\ p' \in BOOLEAN
                                                          ELSE p' = p
<1>5. ASSUME A, NEW v \in Val, Low(d1, d2, ok, pc)!AskWrite(v)  PROVE G
  <2>1. High(reg, did)!AskWrite(v)  BY <1>2, <1>5 DEF Low!AskWrite, High!AskWrite
  <2>. QED BY <1>5, <2>1 DEF Low!AskWrite, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                             Low!Repair
<1>6. ASSUME A, Low(d1, d2, ok, pc)!AskRead  PROVE G
  <2>1. High(reg, did)!AskRead  BY <1>2, <1>6 DEF Low!AskRead, High!AskRead
  <2>. QED BY <1>6, <2>1 DEF Low!AskRead, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                             Low!Repair
<1>7. ASSUME A, Low(d1, d2, ok, pc)!Break  PROVE G
  <2>1. reg' = reg /\ did' = did /\ UNCHANGED <<st, arg, ans, pc>>
    BY <1>2, <1>7 DEF Low!Break
  <2>. QED BY <1>7, <2>1 DEF Low!Break, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                             Low!Repair
<1>8. ASSUME A, Low(d1, d2, ok, pc)!Crash  PROVE G
  <2>1. High(reg, did)!Crash  BY <1>2, <1>8 DEF Low!Crash, High!Crash
  <2>. QED BY <1>8, <2>1 DEF Low!Crash, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                             Low!Repair
<1>9. ASSUME A, Low(d1, d2, ok, pc)!Copy1  PROVE G           \* Do, if disk 1 will survive
  <2>1. (reg' = reg /\ did' = did) \/ High(reg, did)!Do
    BY <1>2, <1>9 DEF Low!Copy1, High!Do
  <2>. QED BY <1>9, <2>1 DEF Low!Copy1, High!Do
<1>10. ASSUME A, Low(d1, d2, ok, pc)!Copy2  PROVE G          \* Do, if it was not Copy1
  <2>1. (reg' = reg /\ did' = did) \/ High(reg, did)!Do
    BY <1>2, <1>10 DEF Low!Copy2, High!Do
  <2>. QED BY <1>10, <2>1 DEF Low!Copy2, High!Do
<1>11. ASSUME A, Low(d1, d2, ok, pc)!EndWrite  PROVE G
  <2>1. High(reg, did)!End  BY <1>2, <1>11 DEF Low!EndWrite, High!End
  <2>. QED BY <1>11, <2>1 DEF Low!EndWrite, High!End
<1>12. ASSUME A, Low(d1, d2, ok, pc)!EndRead  PROVE G
  <2>1. High(reg, did)!End  BY <1>2, <1>12 DEF Low!EndRead, High!End
  <2>. QED BY <1>12, <2>1 DEF Low!EndRead, High!End
<1>13. ASSUME A, Low(d1, d2, ok, pc)!Repair  PROVE G
  <2>1. High(reg, did)!Repair  BY <1>2, <1>13 DEF Low!Repair, High!Repair
  <2>. QED BY <1>13, <2>1 DEF Low!Repair, High!Repair
<1>14. G
  BY <1>1, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF Low!Next
<1>. DEFINE HW == HighWork(reg, did)
            LW == LowWork(d1, d2, ok, pc)
<1>15. \/ HW
       \/ ~LW /\ (st # "idle" => st' = "down" \/ (st' = st /\ pc' = pc))
       \/ st = "write" /\ st' = "write" /\ pc = "copy1" /\ pc' = "copy2"
       \/ st = "write" /\ st' = "write" /\ pc = "copy2" /\ pc' = "ack"
  BY <1>14
<1>16. Progress(d1, d2, ok, pc, HighWork(reg, did))
  <2>. HIDE DEF HW, LW
  <2>1. /\ st = "down"     => HW \/ (~LW /\ st' = "down")
        /\ st = "read"     => HW \/ (~LW /\ (st' = "read" \/ st' = "down"))
        /\ At(pc, "ack")   => HW \/ (~LW /\ (At(pc, "ack")' \/ st' = "down"))
        /\ At(pc, "copy2") => HW \/ At(pc, "ack")' \/ (~LW /\ (At(pc, "copy2")' \/ st' = "down"))
        /\ At(pc, "copy1") => HW \/ At(pc, "copy2")' \/ (~LW /\ (At(pc, "copy1")' \/ st' = "down"))
    BY <1>15 DEF At
  <2>. QED BY <2>1 DEF Progress, HW, LW
<1>. QED BY <1>14, <1>16
--------------------------------------------------------------------------------
LEMMA LowEnabled ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE p, NEW VARIABLE s
  PROVE  Inv(d1, d2, ok, pc, p, s) /\ ~(st = "idle")
           => Low(d1, d2, ok, pc)!CanWork
<1>1. CASE st = "write" /\ pc = "copy1"
  BY <1>1, ExpandENABLED DEF Low!CanWork, Low!Work, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                     Low!Repair, Low!vars
<1>2. CASE st = "down"
  BY <1>2, ExpandENABLED DEF Low!CanWork, Low!Work, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                     Low!Repair, Low!vars
<1>3. CASE st = "read"
  BY <1>3, ExpandENABLED DEF Low!CanWork, Low!Work, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                     Low!Repair, Low!vars
<1>4. CASE st = "write" /\ pc = "copy2"
  BY <1>4, ExpandENABLED DEF Low!CanWork, Low!Work, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                     Low!Repair, Low!vars
<1>5. CASE st = "write" /\ pc = "ack"
  BY <1>5, ExpandENABLED DEF Low!CanWork, Low!Work, Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead,
                     Low!Repair, Low!vars
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Inv

LEMMA HighDisabled ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE did
  PROVE  st = "idle" => ~High(reg, did)!CanWork
BY ExpandENABLED DEF High!CanWork, High!Work, High!Do, High!End, High!Repair, High!vars

LEMMA Start ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE p, NEW VARIABLE s, NEW VARIABLE reg, NEW VARIABLE did
  PROVE  /\ Low(d1, d2, ok, pc)!Init /\ P!ProphecyInit(p) /\ S!AfterInit(all(d1, d2, ok, pc), s)
         /\ reg = regBar(d1, d2, ok, p) /\ did = didBar(d2, ok, pc, p, s)
         => Inv(d1, d2, ok, pc, p, s) /\ High(reg, did)!Init
BY DEF Low!Init, High!Init, Inv, regBar, didBar, P!ProphecyInit, S!AfterInit

LEMMA Refinement ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE p, NEW VARIABLE s,
         NEW VARIABLE reg, NEW VARIABLE did
  PROVE  /\ Low(d1, d2, ok, pc)!Spec
         /\ P!Prophecy(all(d1, d2, ok, pc), p) /\ S!After(all(d1, d2, ok, pc), s)
         /\ [](reg = regBar(d1, d2, ok, p)) /\ [](did = didBar(d2, ok, pc, p, s))
         => High(reg, did)!Spec
<1>1. Inv(d1, d2, ok, pc, p, s)
        => st = "idle" \/ st = "down" \/ st = "read"
           \/ At(pc, "copy1") \/ At(pc, "copy2") \/ At(pc, "ack")
  BY DEF Inv, At
<1>2. HighWork(reg, did) => <<High(reg, did)!Work>>_(High(reg, did)!vars)
  BY DEF HighWork
<1>3. <<Low(d1, d2, ok, pc)!Work>>_(Low(d1, d2, ok, pc)!vars) => LowWork(d1, d2, ok, pc)
  BY DEF LowWork
<1>. QED BY <1>1, <1>2, <1>3, Start, Step, LowEnabled, HighDisabled, PTL
         DEF Low!Spec, High!Spec, Low!Fair, High!Fair, Low!CanWork, High!CanWork,
             P!Prophecy, S!After, Joint, Progress
--------------------------------------------------------------------------------
LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc
  PROVE  Low(d1, d2, ok, pc)!Spec => \EE p : P!Prophecy(all(d1, d2, ok, pc), p)
<1>1. P!Possible(all(d1, d2, ok, pc)) => \EE p : P!Prophecy(all(d1, d2, ok, pc), p)
  BY P!ProphecyExists, AAElim
<1>2. Low(d1, d2, ok, pc)!Init => ok \in BOOLEAN  BY DEF Low!Init
<1>3. ok \in BOOLEAN /\ [Low(d1, d2, ok, pc)!Next]_(Low(d1, d2, ok, pc)!vars) => (ok \in BOOLEAN)'
  BY DEF Low!Next, Low!AskWrite, Low!AskRead, Low!Break, Low!Crash, Low!Work, Low!vars,
         Low!Copy1, Low!Copy2, Low!EndWrite, Low!EndRead, Low!Repair
<1>4. (ok \in BOOLEAN)' => [P!PossibleNext(all(d1, d2, ok, pc))]_(all(d1, d2, ok, pc))
  BY DEF P!PossibleNext, all
<1>5. P!PossibleInit  BY DEF P!PossibleInit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF Low!Spec, P!Possible

LEMMA StutterExists ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc
  PROVE  \EE s : S!After(all(d1, d2, ok, pc), s)
<1>. DEFINE z == all(d1, d2, ok, pc)
<1>1. S!Countable(z) => \EE s : S!After(z, s)  BY S!AfterExists, AAElim
<1>2. S!CountableInit(z) /\ S!CountableNext(z)  BY DEF S!CountableInit, S!CountableNext
<1>. QED BY <1>1, <1>2, PTL DEF S!Countable

THEOREM Implements == LowSpec => HighSpec
<1>1. SUFFICES ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
                      Low(d1, d2, ok, pc)!Spec
               PROVE  HighSpec
  BY EEElim
<1>2. \EE p : P!Prophecy(all(d1, d2, ok, pc), p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(all(d1, d2, ok, pc), p) PROVE HighSpec
  BY <1>2, EEElim
<1>4. \EE s : S!After(all(d1, d2, ok, pc), s)  BY StutterExists, PTL
<1>5. SUFFICES ASSUME NEW VARIABLE s, S!After(all(d1, d2, ok, pc), s) PROVE HighSpec
  BY <1>4, EEElim
<1>6. ASSUME NEW VARIABLE reg, NEW VARIABLE did
      PROVE  [](reg = regBar(d1, d2, ok, p)) /\ [](did = didBar(d2, ok, pc, p, s))
               => High(reg, did)!Spec
  BY <1>1, <1>3, <1>5, Refinement, PTL
<1>. QED BY <1>6, EEIntro
================================================================================
