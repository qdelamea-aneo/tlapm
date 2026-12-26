---------------------- MODULE StutterSetExample ----------------------
(* A stuttering variable that is a set: one more step for each element.
   See module AuxStutterSet. *)
EXTENDS FiniteSetTheorems, TLAPS
VARIABLE done
Batch      == \E B : IsFiniteSet(B) /\ done' = done \cup B
Impl       == done = {} /\ [][Batch]_done
Finish(r)  == r = {} /\ Batch /\ r' = done' \ done
Archive(r) == done' = done /\ \E j \in r : r' = r \ {j}
Spec(r)    == /\ done = {} /\ r = {}
              /\ [][Finish(r) \/ Archive(r)]_<<done, r>>

Q == INSTANCE AuxStutterSet WITH InitTasks <- LAMBDA u : {},
                                 Tasks     <- LAMBDA u, w : w \ u

THEOREM Impl => \EE r : Spec(r)
<1>1. Q!Finite(done) => \EE q : Q!StutterSet(done, q)
  BY Q!StutterSetExists, AAElim
<1>2. Impl => Q!Finite(done)
  <2>1. \A T : Q!IsFiniteSet(T) <=> IsFiniteSet(T)
    BY DEF Q!IsFiniteSet, IsFiniteSet
  <2>2. Q!FiniteInit(done)  BY <2>1, FS_EmptySet DEF Q!FiniteInit
  <2>3. [Batch]_done => [Q!FiniteNext(done)]_done
    <3>1. \A B : (done \cup B) \ done \subseteq B  OBVIOUS
    <3>. QED  BY <2>1, <3>1, FS_Subset DEF Batch, Q!FiniteNext
  <2>. QED  BY <2>2, <2>3, PTL DEF Impl, Q!Finite
<1>3. ASSUME NEW VARIABLE q
      PROVE  Q!StutterSet(done, q) => (Impl => \EE r : Spec(r))
  <2>1. Q!StutterSetInit(done, q) => q = {}
    BY DEF Q!StutterSetInit
  <2>2. [Batch]_done /\ [Q!StutterSetNext(done, q)]_<<q, done>>
          => [Finish(q) \/ Archive(q)]_<<done, q>>
    BY DEF Q!StutterSetNext, Finish, Archive
  <2>3. Q!StutterSet(done, q) /\ Impl => Spec(q)
    BY <2>1, <2>2, PTL DEF Q!StutterSet, Impl, Spec
  <2>. QED  BY <2>3, EEIntro
<1>4. (\EE q : Q!StutterSet(done, q)) => (Impl => \EE r : Spec(r))
  BY <1>3, EEElim
<1>. QED  BY <1>1, <1>2, <1>4, PTL
======================================================================
