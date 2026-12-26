---- MODULE auxlib_prophecy_test ----
(* False theorems about prophecy variables, attacked with the theorems of
   AuxProphecy and AuxProphecyArray.  Each theorem has one obligation that
   must fail. *)
EXTENDS Integers, TLAPS
VARIABLE y

\* p \in {0, 1} is the next value of y
P == INSTANCE AuxProphecy WITH Values <- {0, 1},
                               Uses   <- LAMBDA u, w : TRUE,
                               Good   <- LAMBDA i, u, w : w = i

\* The premise is missing.  False if y becomes 2.
THEOREM \EE p : P!Prophecy(y, p)
BY P!ProphecyExists, AAElim

\* The premise is false for y = 0, 2: the step <1>2 cannot be proved.
THEOREM y = 0 /\ [][y' = y + 2]_y => \EE p : P!Prophecy(y, p)
<1>1. P!PossibleInit  BY DEF P!PossibleInit
<1>2. [y' = y + 2]_y => [P!PossibleNext(y)]_y  BY DEF P!PossibleNext
<1>3. P!Possible(y) => \EE p : P!Prophecy(y, p)  BY P!ProphecyExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF P!Possible

\* p' = p is added: p cannot follow y = 0, 1, 0, 1, ...
THEOREM P!Possible(y)
        => \EE p : /\ P!ProphecyInit(p)
                   /\ [][P!ProphecyNext(y, p) /\ p' = p]_<<p, y>>
BY P!ProphecyExists, AAElim

\* The condition of the IF mentions p.  False for y = 0, 1, 0, 1, ...: a
\* step with p # y' would have to satisfy p = y', so p = y' at each step,
\* and p' = p.
THEOREM P!Possible(y)
        => \EE p : /\ P!ProphecyInit(p)
                   /\ [][/\ y' # y
                         /\ IF p # y' THEN y' = p /\ p' \in {0, 1}
                                      ELSE p' = p]_<<p, y>>
BY P!ProphecyExists, AAElim

\* The set of predictions is empty; no step uses a prediction.
E == INSTANCE AuxProphecy WITH Values <- {},
                               Uses   <- LAMBDA u, w : FALSE,
                               Good   <- LAMBDA i, u, w : TRUE
THEOREM \EE p : E!Prophecy(y, p)
<1>1. E!PossibleInit  BY DEF E!PossibleInit
<1>2. [E!PossibleNext(y)]_y  BY DEF E!PossibleNext
<1>3. E!Possible(y) => \EE p : E!Prophecy(y, p)  BY E!ProphecyExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF E!Possible

\* The same for an array.  (With an empty index set it would be true.)
F == INSTANCE AuxProphecyArray WITH Index  <- {0},
                                    Values <- {},
                                    Uses   <- LAMBDA d, u, w : FALSE,
                                    Good   <- LAMBDA d, i, u, w : TRUE
THEOREM \EE p : F!Prophecy(y, p)
<1>1. F!PossibleInit  BY DEF F!PossibleInit
<1>2. [F!PossibleNext(y)]_y  BY DEF F!PossibleNext
<1>3. F!Possible(y) => \EE p : F!Prophecy(y, p)  BY F!ProphecyExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF F!Possible

\* Two elements of the index set predict the same step differently: only
\* one of p[0] = y', p[1] = y' + 1 is possible in {0, 1} if y' = 1.
G == INSTANCE AuxProphecyArray WITH Index  <- {0, 1},
                                    Values <- {0, 1},
                                    Uses   <- LAMBDA d, u, w : TRUE,
                                    Good   <- LAMBDA d, i, u, w : i = w + d
THEOREM y = 0 /\ [][y' \in {0, 1}]_y => \EE p : G!Prophecy(y, p)
<1>1. G!PossibleInit  BY DEF G!PossibleInit
<1>2. [y' \in {0, 1}]_y => [G!PossibleNext(y)]_y  BY DEF G!PossibleNext
<1>3. G!Possible(y) => \EE p : G!Prophecy(y, p)  BY G!ProphecyExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF G!Possible
====
stderr: 7/[0-9]+ obligations failed
