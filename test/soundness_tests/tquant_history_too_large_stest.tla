---- MODULE tquant_history_too_large_stest ----
(* A rule step on a formula that is too large to be expanded must be
   refused, whatever the way in which the check is given up (size limit
   or internal timeout).

   The theorem is false: a step that changes x would have to satisfy
   h' = IF h' = 0 THEN 1 ELSE 0, which no value of h' does.  So the
   formula holds only for the behaviors in which x never changes. *)
EXTENDS TLAPS
VARIABLES x, y
D0 == <<x, y>>
D1 == <<D0, D0>>
D2 == <<D1, D1>>
D3 == <<D2, D2>>
D4 == <<D3, D3>>
D5 == <<D4, D4>>
D6 == <<D5, D5>>
D7 == <<D6, D6>>
D8 == <<D7, D7>>
D9 == <<D8, D8>>
D10 == <<D9, D9>>
D11 == <<D10, D10>>
D12 == <<D11, D11>>
D13 == <<D12, D12>>
D14 == <<D13, D13>>
D15 == <<D14, D14>>
D16 == <<D15, D15>>
D17 == <<D16, D16>>
D18 == <<D17, D17>>
D19 == <<D18, D18>>
D20 == <<D19, D19>>
D21 == <<D20, D20>>
D22 == <<D21, D21>>
D23 == <<D22, D22>>
D24 == <<D23, D23>>
D25 == <<D24, D24>>
D26 == <<D25, D25>>
D27 == <<D26, D26>>
D28 == <<D27, D27>>
D29 == <<D28, D28>>
D30 == <<D29, D29>>
D31 == <<D30, D30>>
D32 == <<D31, D31>>
D33 == <<D32, D32>>
D34 == <<D33, D33>>
D35 == <<D34, D34>>
D36 == <<D35, D35>>
D37 == <<D36, D36>>
D38 == <<D37, D37>>
D39 == <<D38, D38>>
D40 == <<D39, D39>>

THEOREM \EE h : (h = D40) /\ [][x' # x /\ h' = (IF h' = 0 THEN 1 ELSE 0)]_<<h, x>>
BY EEHistory
====
