---- MODULE tquant_wrapper_history_cdot_stest ----
(* \cdot under two levels of INSTANCE, in the new value of a history
   variable.  R!I(h)!Chg is (x' = x /\ h' = h) \cdot (h' # h), that is
   h' # h: the new value of h depends on h'.  The formula is not the one of
   the history variable H, in which h' = h + 1.
   The theorem is false: the action is h' = IF h' # h THEN h ELSE h + 1,
   which no step satisfies (h is a number), so that the formula requires
   x never to change.  Counter-model: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLE x
R == INSTANCE WrapMidT
H == INSTANCE AuxHistory WITH Init <- LAMBDA u : 0, Update <- LAMBDA u, w, g : g + 1
THEOREM \EE h : (h = 0) /\ [][x' # x /\ h' = IF R!I(h)!Chg THEN h ELSE h + 1]_<<h, x>>
BY H!HistoryExists, AAElim
====
