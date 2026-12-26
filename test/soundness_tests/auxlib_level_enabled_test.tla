---- MODULE auxlib_level_enabled_test ----
(* The operator Update of AuxHistory is replaced by one that evaluates its
   argument under ENABLED.  ENABLED (g' # g) is FALSE for a constant g and
   TRUE for a variable.  With the first reading in the step <2>1 and the
   second one in the library, the theorem, which is false if x changes twice,
   would be proved. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : 0,
       Update <- LAMBDA u, w, g : ENABLED (g' # g)
THEOREM \EE h : [][x' # x /\ h' = FALSE /\ h' = TRUE]_<<h, x>>
<1>1. \EE h : H!History(x, h)  BY H!HistoryExists, AAElim
<1>2. ASSUME NEW VARIABLE h
      PROVE  H!History(x, h) => \EE k : [][x' # x /\ k' = FALSE /\ k' = TRUE]_<<k, x>>
  <2>1. [H!HistoryNext(x, h)]_<<h, x>> => [x' # x /\ h' = FALSE /\ h' = TRUE]_<<h, x>>
    BY ExpandENABLED DEF H!HistoryNext
  <2>2. H!History(x, h) => [][x' # x /\ h' = FALSE /\ h' = TRUE]_<<h, x>>
    BY <2>1, PTL DEF H!History
  <2>. QED BY <2>2, EEIntro
<1>. QED BY <1>1, <1>2, EEElim
====
result: 3
stderr: Level error in instantiating module 'AuxHistory': .* substituted for 'Update' is 1
sany-rejects: Level error in instantiating module
