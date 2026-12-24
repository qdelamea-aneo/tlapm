---- MODULE EEHistory_forms_test ----
(* The forms of the action that EEHistory accepts: the update h' = g
   alone, or together with one conjunct that says that the rest v of the
   subscript changes, written v' # v, ~(v' = v) or ~UNCHANGED v. *)
EXTENDS Naturals, TLAPS
VARIABLES x, y
vars == <<x, y>>

(* the update alone: h takes the value g at every step *)
THEOREM H1 == \EE h : (h = y) /\ [][h' = y']_<<h, y>>
BY EEHistory

THEOREM H2 == \EE h : (h = 0) /\ [][h' = h + 1]_<<h, x>>
BY EEHistory

THEOREM H3 == \EE h : (h = <<>>) /\ [][h' = <<h, x, x'>>]_<<h, x, y>>
BY EEHistory

(* "v changes" written with UNCHANGED or with a negated equation *)
THEOREM H4 == \EE h : (h = 0) /\ [][~UNCHANGED x /\ h' = h + 1]_<<h, x>>
BY EEHistory

THEOREM H5 == \EE h : (h = 0) /\ [][~UNCHANGED vars /\ h' = h + 1]_<<h, vars>>
BY EEHistory

THEOREM H6 == \EE h : (h = 0) /\ [][~UNCHANGED <<x, y>> /\ h' = h + 1]_<<h, x, y>>
BY EEHistory

THEOREM H7 == \EE h : (h = 0) /\ [][~(x' = x) /\ h' = x]_<<h, x>>
BY EEHistory

THEOREM H8 == \EE h : (h = 0) /\ [][h' = x /\ ~(x = x')]_<<x, h>>
BY EEHistory

(* through definitions *)
Changed(v) == ~UNCHANGED v
Upd(h) == h' = h + 1
HSpec(h) == (h = 0) /\ [][Changed(vars) /\ Upd(h)]_<<h, vars>>
THEOREM H9 == \EE h : HSpec(h)
BY EEHistory
====
stderr: All [0-9]+ obligations proved
