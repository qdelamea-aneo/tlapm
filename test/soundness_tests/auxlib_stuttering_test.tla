---- MODULE auxlib_stuttering_test ----
(* False theorems about clocks and stuttering variables, attacked with the
   theorems of AuxClock, AuxStuttering and AuxStutterSet.  Each theorem has
   one obligation that must fail. *)
EXTENDS Integers, TLAPS
VARIABLES x, y
C == INSTANCE AuxClock

(* CLOCKS *)

\* the goal has a second conjunct, outside of the quantifier
THEOREM (\EE t : C!Clock(t)) /\ x = 0
BY C!ClockExists

\* <<t' = t>>_t is FALSE
THEOREM \EE t : t = FALSE /\ [][t' = ~t]_t /\ []<><<t' = t>>_t
BY C!ClockExists

\* no inserted step: the clock changes only with x.  False if x stops.
THEOREM \EE t : /\ t = FALSE
                /\ [][t' = ~t /\ x' # x]_<<t, x>>
                /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim

\* every step leaves x unchanged
THEOREM \EE t : t = FALSE /\ [][t' = ~t /\ x' = x]_<<t, x>> /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim

\* t /\ x' = x: no step is possible from t = FALSE
THEOREM \EE t : /\ t = FALSE
                /\ [][t' = ~t /\ (t /\ x' = x)]_<<t, x>>
                /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim

\* <>[]t: x cannot change any more
THEOREM \EE t : t = FALSE /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>> /\ <>[]t
BY C!PaceExists, AAElim

\* a further condition on the steps of x, and on x
THEOREM \EE t : /\ t = FALSE
                /\ [][t' = ~t /\ (t \/ x' = x) /\ [x' = x + 1]_x]_<<t, x>>
                /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim
THEOREM \EE t : C!Pace(x, t) /\ [](x = 0)
BY C!PaceExists, AAElim

\* x changes infinitely often
THEOREM \EE t : t = FALSE /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>> /\ []<><<t' = ~t>>_x
BY C!PaceExists, AAElim

\* from t = FALSE, x must change
THEOREM \EE t : /\ t = FALSE
                /\ [][t' = ~t /\ (t \/ x' # x)]_<<t, x>>
                /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim

\* t never changes
THEOREM \EE t : /\ t = FALSE
                /\ [][t' = t /\ (t \/ x' = x)]_<<t, x>>
                /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim

\* x' = y: false for x = 0 and y = 1 forever
THEOREM \EE t : /\ t = FALSE
                /\ [][t' = ~t /\ (t \/ x' = y)]_<<t, x>>
                /\ []<><<t' = ~t>>_t
BY C!PaceExists, AAElim

\* t is a component of the tuple that stops when t is FALSE: t and x could
\* never change
THEOREM \EE t : C!Pace(<<x, t>>, t)
BY C!PaceExists, AAElim

(* STUTTERING VARIABLES *)

\* a negative count never reaches 0
M == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : -1, Count <- LAMBDA u, w : 0
THEOREM \EE s : M!After(x, s)
<1>1. M!CountableInit(x)  BY DEF M!CountableInit
<1>2. [M!CountableNext(x)]_x  BY DEF M!CountableNext
<1>3. M!Countable(x) => \EE s : M!After(x, s)  BY M!AfterExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF M!Countable

\* the premise is missing.  False if x becomes -1.
N == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 0, Count <- LAMBDA u, w : w
THEOREM \EE s : N!After(x, s)
BY N!AfterExists, AAElim
THEOREM \EE s, m : N!Before(x, s, m)
BY N!BeforeExists, AAElim

\* x changes when s = 0, not when s = 1
S == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 0, Count <- LAMBDA u, w : 1
THEOREM ASSUME NEW VARIABLE s
        PROVE  S!After(x, s) => [][s = 1]_x
<1>1. [S!AfterNext(x, s)]_<<s, x>> => [s = 1]_x  BY DEF S!AfterNext
<1>. QED BY <1>1, PTL DEF S!After

\* a variable that is not in the tuple can change during an inserted step
THEOREM ASSUME NEW VARIABLE s
        PROVE  S!After(x, s) => [][x' = x => y' = y]_<<s, x, y>>
<1>1. [S!AfterNext(x, s)]_<<s, x>> => [x' = x => y' = y]_<<s, x, y>>
  BY DEF S!AfterNext
<1>. QED BY <1>1, PTL DEF S!After

\* an infinite set of tasks is never empty after finitely many steps
Q == INSTANCE AuxStutterSet WITH InitTasks <- LAMBDA u : Nat, Tasks <- LAMBDA u, w : {}
THEOREM \EE q : Q!StutterSet(x, q)
BY Q!StutterSetExists, AAElim

\* k = 0 contradicts the formula of INSERT
I == INSTANCE AuxKernel
THEOREM \EE s : I!Insert(x, 0, s)
<1>1. [](0 \in Nat \ {0}) => \EE s : I!Insert(x, 0, s)  BY I!InsertExists, AAElim
<1>2. 0 \in Nat \ {0}  OBVIOUS
<1>. QED BY <1>1, <1>2, PTL
====
stderr: 20/[0-9]+ obligations failed
