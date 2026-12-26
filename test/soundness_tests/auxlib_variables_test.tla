---- MODULE auxlib_variables_test ----
(* Attacks on the names of variables: the library theorems are used for a
   variable that the goal binds, for the same variable twice, or with
   constants that have the names of the bound variables of the library.
   Every theorem is false, and has one obligation that must fail. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

(* THE BOUND VARIABLE AS AN ARGUMENT OF THE LIBRARY *)

\* h would be its own history: h = h + 1
H == INSTANCE AuxHistory WITH Init <- LAMBDA u : u + 1, Update <- LAMBDA u, w, g : g
THEOREM \EE h : H!History(h, h)
BY H!HistoryExists, AAElim

\* the same in a tuple
T == INSTANCE AuxHistory WITH Init <- LAMBDA u : u[2] + 1, Update <- LAMBDA u, w, g : g
THEOREM \EE h : T!History(<<x, h>>, h)
BY T!HistoryExists, AAElim

\* the same through a definition that binds h: the step <1>1 is true, and
\* the formula K(h) is not the body of the goal
K(z) == \EE h : H!History(z, h)
THEOREM \EE h : H!History(h, h)
<1>1. ASSUME NEW VARIABLE h PROVE K(h)  BY H!HistoryExists, AAElim DEF K
<1>. QED BY <1>1, EEIntro DEF K

\* s counts the steps before s itself may change
A == INSTANCE AuxKernel
THEOREM \EE s : A!Insert(s, 1, s)
<1>1. [](1 \in Nat \ {0}) => \EE s : A!Insert(s, 1, s)  BY A!InsertExists, AAElim
<1>2. 1 \in Nat \ {0}  OBVIOUS
<1>. QED BY <1>1, <1>2, PTL

\* the number of steps depends on s: s = s + 1
THEOREM [](x \in Nat \ {0}) => \EE s : A!Insert(x, s + 1, s)
BY A!InsertExists, AAElim

\* t would contain itself, and t[0] would be both <<x, t>> and x
THEOREM \EE c, t : A!Trace(<<x, t>>, c, t) /\ t[0] = x
BY A!TraceExists, AAElim

(* THE SAME VARIABLE TWICE *)

\* s = m: false for a step of the countdown
S == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 0, Count <- LAMBDA u, w : 1
THEOREM [][S!CountableNext(x)]_x => \EE s : S!Before(x, s, s)
BY S!BeforeExists, AAElim

\* the counter is one of the visible variables: false if y is not 0
THEOREM S!Countable(x) => S!After(x, y)
<1>1. S!Countable(x) => \EE s : S!After(x, s)  BY S!AfterExists, AAElim
<1>2. ASSUME NEW VARIABLE s PROVE S!After(x, s) => S!After(x, y)  BY EEElim
<1>. QED BY <1>1, <1>2, EEElim

(* THE NAMES OF THE LIBRARY *)

\* If h or v in Init were captured by the binders of the library, Init would
\* speak of the history variable, or of x.
CONSTANTS h, v
I == INSTANCE AuxHistory WITH Init <- LAMBDA u : h + 1, Update <- LAMBDA u, w, g : g
J == INSTANCE AuxHistory WITH Init <- LAMBDA u : v, Update <- LAMBDA u, w, g : g
THEOREM h \in Nat => FALSE
<1>1. \EE k : I!History(x, k)  BY I!HistoryExists, AAElim
<1>2. ASSUME NEW VARIABLE k PROVE I!History(x, k) => (h \in Nat => FALSE)
  <2>1. I!HistoryInit(x, k) => k = h + 1  BY DEF I!HistoryInit
  <2>2. k = h + 1 /\ h \in Nat => FALSE  OBVIOUS
  <2>. QED BY <2>1, <2>2, PTL DEF I!History
<1>. QED BY <1>1, <1>2, EEElim
THEOREM \EE k : [](k = x)  /\ J!HistoryInit(x, k)
<1>1. J!HistoryInit(x, x)  BY DEF J!HistoryInit
<1>2. x = x  OBVIOUS
<1>3. [](x = x)  BY <1>2, PTL
<1>. QED BY <1>1, <1>3, EEIntro

(* TIME *)

\* a state function is needed, not an action: v would be x'
L == INSTANCE AuxHistory WITH Init <- LAMBDA u : u, Update <- LAMBDA u, w, g : w
THEOREM \EE k : k = x /\ [][x' # x /\ k = x']_<<k, x>>
BY L!HistoryExists, AAElim

\* the history of x is not the history of y
THEOREM \EE k : L!History(x, k) /\ [](k = y)
<1>1. \EE k : L!History(x, k)  BY L!HistoryExists, AAElim
<1>2. ASSUME NEW VARIABLE k PROVE L!History(x, k) => [](k = x)
  <2>1. L!HistoryInit(x, k) => k = x  BY DEF L!HistoryInit
  <2>2. k = x /\ [L!HistoryNext(x, k)]_<<k, x>> => (k = x)'  BY DEF L!HistoryNext
  <2>. QED BY <2>1, <2>2, PTL DEF L!History
<1>. QED BY <1>1, <1>2, EEElim, EEIntro
====
stderr: 12/[0-9]+ obligations failed
