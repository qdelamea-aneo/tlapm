---- MODULE AuxLibrary_test ----
(* Uses of the library of auxiliary variables with unusual parameters: other
   spellings of the formulas, state functions and constants in place of
   variables, equal variables, constants that have the names of bound
   variables of the library.  All theorems are true. *)
EXTENDS Integers, FiniteSetTheorems, TLAPS
VARIABLES x, y
CONSTANT Op(_)

(* HISTORY *)

H == INSTANCE AuxHistory WITH Init   <- LAMBDA u : Op(u),
                              Update <- LAMBDA u, w, g : <<g, u, Op(w)>>

\* the formula written out
THEOREM H1 == \EE h : (h = Op(x)) /\ [][x' # x /\ h' = <<h, x, Op(x')>>]_<<h, x>>
BY H!HistoryExists, AAElim

\* another formula that follows from it
Other(h) == [][~UNCHANGED x /\ <<h, x, Op(x')>> = h']_<<x, h>> /\ Op(x) = h
THEOREM H1b == \EE h : Other(h)
<1>1. ASSUME NEW VARIABLE h PROVE H!History(x, h) => \EE h_ : Other(h_)
  <2>1. H!HistoryInit(x, h) => Op(x) = h  BY DEF H!HistoryInit
  <2>2. [H!HistoryNext(x, h)]_<<h, x>>
        => [~UNCHANGED x /\ <<h, x, Op(x')>> = h']_<<x, h>>
    BY DEF H!HistoryNext
  <2>3. H!History(x, h) => Other(h)  BY <2>1, <2>2, PTL DEF H!History, Other
  <2>. QED BY <2>3, EEIntro
<1>2. \EE h : H!History(x, h)  BY H!HistoryExists, AAElim
<1>. QED BY <1>1, <1>2, EEElim

\* under an antecedent
THEOREM H2 == [](x = 0) => \EE h : H!History(x, h)
BY H!HistoryExists, AAElim

\* a tuple, also of expressions and with the same variable twice
THEOREM H3 == \EE h : H!History(<<x, y>>, h)
BY H!HistoryExists, AAElim
THEOREM H4 == \EE h : H!History(<<x + y, {x}, 3>>, h)
BY H!HistoryExists, AAElim
THEOREM H5 == \EE h : H!History(<<x, x>>, h)
BY H!HistoryExists, AAElim

\* a state function with ENABLED; a constant
THEOREM H6 == \EE h : H!History(IF ENABLED (x' # y) THEN x + 1 ELSE {y}, h)
BY H!HistoryExists, AAElim
THEOREM H7 == ASSUME NEW c PROVE \EE h : H!History(c, h)
BY H!HistoryExists, AAElim

\* a history of a history: h2 depends on h1
THEOREM H8 == \EE h1, h2 : H!History(x, h1) /\ H!History(<<x, h1>>, h2)
<1>1. \EE h1 : H!History(x, h1)  BY H!HistoryExists, AAElim
<1>2. ASSUME NEW VARIABLE h1
      PROVE  H!History(x, h1)
             => \EE h1_, h2 : H!History(x, h1_) /\ H!History(<<x, h1_>>, h2)
  <2>1. \EE h2 : H!History(<<x, h1>>, h2)  BY H!HistoryExists, AAElim
  <2>2. ASSUME NEW VARIABLE h2
        PROVE  H!History(x, h1) /\ H!History(<<x, h1>>, h2)
               => \EE h1_, h2_ : H!History(x, h1_) /\ H!History(<<x, h1_>>, h2_)
    BY EEIntro
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, <1>2, EEElim

(* NAMES.  h, v, p, s, i are bound in the library. *)

CONSTANTS h, v, p, s, i
I == INSTANCE AuxHistory WITH Init   <- LAMBDA u : <<h, v, u>>,
                              Update <- LAMBDA u, w, g : <<h, v, g>>
THEOREM N1 == \EE k : k = <<h, v, x>> /\ [][x' # x /\ k' = <<h, v, k>>]_<<k, x>>
BY I!HistoryExists, AAElim
J == INSTANCE AuxProphecy WITH Values <- {p, i},
                               Uses   <- LAMBDA u, w : u # v,
                               Good   <- LAMBDA j, u, w : j = <<p, i, w>>
THEOREM N2 == J!Possible(x)
              => \EE k : /\ k \in {p, i}
                         /\ [][/\ x' # x
                               /\ IF x # v THEN k = <<p, i, x'>> /\ k' \in {p, i}
                                           ELSE k' = k]_<<k, x>>
BY J!ProphecyExists, AAElim DEF J!ProphecyInit, J!ProphecyNext

(* PROPHECY: what follows from the prediction, for a state function *)

P == INSTANCE AuxProphecy WITH Values <- Int,
                               Uses   <- LAMBDA u, w : u[2] = 0 /\ w[2] = 1,
                               Good   <- LAMBDA j, u, w : w[1] = j
THEOREM P1 == y = 0 /\ [][x' \in Int]_<<x, y>>
              => \EE k : P!Prophecy(<<x + 1, y>>, k)
<1>1. P!PossibleInit  BY 0 \in Int DEF P!PossibleInit
<1>2. [x' \in Int]_<<x, y>> => [P!PossibleNext(<<x + 1, y>>)]_<<x + 1, y>>
  BY DEF P!PossibleNext
<1>3. P!Possible(<<x + 1, y>>) => \EE k : P!Prophecy(<<x + 1, y>>, k)
  BY P!ProphecyExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF P!Possible

(* CLOCKS *)

C == INSTANCE AuxClock
THEOREM C1 == \EE t : (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t
BY C!ClockExists DEF C!Clock, C!ClockInit, C!ClockNext
THEOREM C2 == \EE t : C!Pace(<<x, y>>, t)
BY C!PaceExists, AAElim
THEOREM C3 == ASSUME NEW VARIABLE z PROVE \EE t : C!Pace(<<x, z>>, t)
BY C!PaceExists, AAElim
THEOREM C4 == \EE t : C!Pace(IF x = y THEN 0 ELSE x + 1, t)
BY C!PaceExists, AAElim

(* STUTTERING *)

S == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 2,
                                 Count     <- LAMBDA u, w : IF w = u + 1 THEN 1 ELSE 0
THEOREM S1 == S!Countable(x)
<1>1. S!CountableInit(x)  BY DEF S!CountableInit
<1>2. [S!CountableNext(x)]_x  BY DEF S!CountableNext
<1>. QED BY <1>1, <1>2, PTL DEF S!Countable
THEOREM S2 == \EE k : S!After(x, k)
<1>1. S!Countable(x) => \EE k : S!After(x, k)  BY S!AfterExists, AAElim
<1>. QED BY <1>1, S1, PTL
THEOREM S3 == \EE k, m : S!Before(x, k, m)
<1>1. [][S!CountableNext(x)]_x => \EE k, m : S!Before(x, k, m)
  BY S!BeforeExists, AAElim
<1>2. [S!CountableNext(x)]_x  BY DEF S!CountableNext
<1>. QED BY <1>1, <1>2, PTL

Q == INSTANCE AuxStutterSet WITH InitTasks <- LAMBDA u : {},
                                 Tasks     <- LAMBDA u, w : {u, w}
THEOREM Q1 == \EE q : Q!StutterSet(<<x, y>>, q)
<1>0. ASSUME NEW a, NEW b PROVE Q!IsFiniteSet({}) /\ Q!IsFiniteSet({a, b})
  <2>1. \A z : Q!IsFiniteSet(z) <=> IsFiniteSet(z)  BY DEF Q!IsFiniteSet, IsFiniteSet
  <2>2. IsFiniteSet({}) /\ IsFiniteSet({a})  BY FS_EmptySet, FS_Singleton
  <2>3. IsFiniteSet({a} \cup {b})  BY <2>2, FS_AddElement
  <2>4. {a} \cup {b} = {a, b}  OBVIOUS
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>1. Q!FiniteInit(<<x, y>>)  BY <1>0 DEF Q!FiniteInit
<1>2. [Q!FiniteNext(<<x, y>>)]_<<x, y>>
  <2>1. Q!IsFiniteSet({<<x, y>>, <<x, y>>'})  BY <1>0
  <2>. QED BY <2>1 DEF Q!FiniteNext
<1>3. Q!Finite(<<x, y>>) => \EE q : Q!StutterSet(<<x, y>>, q)
  BY Q!StutterSetExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Q!Finite

(* THE KERNEL *)

K == INSTANCE AuxKernel
THEOREM K1 == \EE c, t : K!Trace(<<x, y + 1>>, c, t)
BY K!TraceExists, AAElim
THEOREM K2 == [](x \in Nat) => \EE k : K!Insert(y, x + 1, k)
<1>1. [](x + 1 \in Nat \ {0}) => \EE k : K!Insert(y, x + 1, k)
  BY K!InsertExists, AAElim
<1>2. x \in Nat => x + 1 \in Nat \ {0}  OBVIOUS
<1>. QED BY <1>1, <1>2, PTL
====
stderr: All [0-9]+ obligations proved
