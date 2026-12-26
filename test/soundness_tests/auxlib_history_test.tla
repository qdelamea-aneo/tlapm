---- MODULE auxlib_history_test ----
(* False theorems about history variables, attacked with the theorem of
   AuxHistory for the closest legal instance.  Each theorem has one
   obligation that must fail: the goal is not an instance of the theorem.
   "No solution" means that no value of h' satisfies the action, so that a
   behavior in which x changes is a counter-model. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

\* h never changes; h alternates between 0 and 1; h is the last value of x
K == INSTANCE AuxHistory WITH Init <- LAMBDA u : 0, Update <- LAMBDA u, w, g : g
A == INSTANCE AuxHistory WITH Init   <- LAMBDA u : 0,
                              Update <- LAMBDA u, w, g : IF g = 0 THEN 1 ELSE 0
L == INSTANCE AuxHistory WITH Init <- LAMBDA u : 0, Update <- LAMBDA u, w, g : u

(* THE NEW VALUE DEPENDS ON ITSELF *)

\* h' = IF h' = 0 THEN 1 ELSE 0: no solution
THEOREM \EE h : h = 0 /\ [][x' # x /\ h' = IF h' = 0 THEN 1 ELSE 0]_<<h, x>>
BY A!HistoryExists, AAElim

\* the same, h' being hidden in a definition that primes its parameter
Nxt(a) == a'
Upd(a) == IF Nxt(a) = 0 THEN 1 ELSE 0
THEOREM \EE h : h = 0 /\ [][x' # x /\ h' = Upd(h)]_<<h, x>>
BY A!HistoryExists, AAElim

\* ... in a CHOOSE
THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF (CHOOSE z : z = h') = 0 THEN 1 ELSE 0]_<<h, x>>
BY A!HistoryExists, AAElim

\* ... in a primed EXCEPT
THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF [[a |-> 0] EXCEPT !.a = h]'.a = 0
                                THEN 1 ELSE 0]_<<h, x>>
BY A!HistoryExists, AAElim

\* ... in a LET
THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = LET n == h'
                                  f(a) == IF a = 0 THEN 1 ELSE 0
                              IN  f(n)]_<<h, x>>
BY A!HistoryExists, AAElim

\* ... in UNCHANGED h: h' = IF h' = h THEN (not h) ELSE h, no solution
THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF UNCHANGED h
                                THEN (IF h = 0 THEN 1 ELSE 0) ELSE h]_<<h, x>>
BY A!HistoryExists, AAElim

\* ... in a subscript
THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF [FALSE]_h
                                THEN (IF h = 0 THEN 1 ELSE 0) ELSE h]_<<h, x>>
BY A!HistoryExists, AAElim

\* the initial value depends on itself: false for every behavior
THEOREM \EE h : h = (IF h = 0 THEN 1 ELSE 0) /\ [][x' # x /\ h' = h]_<<h, x>>
BY K!HistoryExists, AAElim

(* THE ACTION CONSTRAINS x *)

\* x' = x instead of x' # x: false if x changes
THEOREM \EE h : h = 0 /\ [][h' = h /\ x' = x]_<<h, x>>
BY K!HistoryExists, AAElim
THEOREM \EE h : h = 0 /\ [][~(x' # x) /\ h' = h]_<<h, x>>
BY K!HistoryExists, AAElim
THEOREM \EE h : h = 0 /\ [][UNCHANGED x /\ h' = h]_<<h, x>>
BY K!HistoryExists, AAElim

\* the condition is about y: false if x changes and y does not
THEOREM \EE h : h = 0 /\ [][y' # y /\ h' = h]_<<h, x>>
BY K!HistoryExists, AAElim
THEOREM \EE h : h = 0 /\ [][~UNCHANGED y /\ h' = h]_<<h, x>>
BY K!HistoryExists, AAElim

\* false if x changes from 0 to 1 and y is always 1
THEOREM \EE h : h = 0 /\ [][~(x' = y) /\ h' = h]_<<h, x>>
BY K!HistoryExists, AAElim

\* a step that changes y and not x changes the subscript
THEOREM \EE h : h = 0 /\ [][~(x' = x) /\ ~(y' = y) /\ h' = h]_<<h, x, y>>
BY K!HistoryExists, AAElim
THEOREM \EE h : h = 0 /\ [][~UNCHANGED x /\ h' = h]_<<h, x, y>>
BY K!HistoryExists, AAElim

\* two updates that contradict each other: x cannot change
THEOREM \EE h : h = 0 /\ [][x' # x /\ h' = 0 /\ h' = 1]_<<h, x>>
BY K!HistoryExists, AAElim

(* A HISTORY THAT READS THE FUTURE *)

\* h = x' is a prediction; with h = 0 it is false if the first new value of
\* x is 1
THEOREM \EE h : h = 0 /\ [][x' # x /\ h = x']_<<h, x>>
BY L!HistoryExists, AAElim

\* h is the next value of x from the start: false, as the previous one, for
\* the goal says h = 0 initially and x' = h at the first change
THEOREM \EE h : h = 0 /\ [][x' # x /\ x' = h /\ h' = x]_<<h, x>>
BY L!HistoryExists, AAElim
====
stderr: 19/[0-9]+ obligations failed
