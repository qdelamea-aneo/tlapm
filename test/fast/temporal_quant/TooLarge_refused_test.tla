---- MODULE TooLarge_refused_test ----
(* The rules expand all definitions.  A formula whose expansion is very
   large (here about 2^41 nodes) is refused with a message that says so,
   quickly and on every run alike.  The theorem is true, and EEIntro
   would accept it if it could look at the formula.  One obligation, which
   must fail. *)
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

THEOREM T == ASSUME NEW VARIABLE z, z = D40
             PROVE  \EE h : h = D40
BY EEIntro
====
stderr: The rule EEIntro does not apply
stderr: too large after expanding all definitions
stderr: 1/[0-9]+ obligations failed
