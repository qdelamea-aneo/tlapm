---- MODULE EEIntro_test ----
(* The rule EEIntro: accepted shapes. *)
EXTENDS TLAPS
VARIABLES x, y

K(h) == /\ [](h = x)
        /\ [][h' = x']_<<h, x>>
        /\ WF_<<h, x>>(h' = x')

(**** witness: a declared variable ****)

(* the fact F(v) is an assumption; v is a NEW VARIABLE *)
THEOREM V1 == ASSUME NEW VARIABLE v, [](v = x) PROVE \EE h : [](h = x)
BY EEIntro

(* the facts are the antecedents of the goal; definition folded, with
   ENABLED inside (WF) *)
THEOREM V2 == ASSUME NEW VARIABLE v PROVE K(v) => \EE h : K(h)
BY EEIntro

(* several bound variables *)
THEOREM V3 == ASSUME NEW VARIABLE a, NEW VARIABLE b, [](a = b), [](b = x)
              PROVE  \EE p, q : [](q = x) /\ [](p = q)
BY EEIntro

(* one fact per conjunct, from steps; the witness is a module variable *)
THEOREM V4 == [](y = x) /\ [](x = 0) => \EE h : [](h = x) /\ [](h = 0)
<1>1. SUFFICES ASSUME [](y = x), [](x = 0) PROVE \EE h : [](h = x) /\ [](h = 0)
  BY PTL
<1>2. [](y = 0)
  <2>1. y = x /\ x = 0 => y = 0  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1>3. [](y = x)  BY <1>1
<1> QED BY <1>2, <1>3, EEIntro

(**** witness: a state function ****)

(* assumption form *)
THEOREM E1 == \EE h : [](h = <<x, y>>)
<1>1. ASSUME NEW VARIABLE h, [](h = <<x, y>>) PROVE [](h = <<x, y>>)
  BY <1>1
<1> QED BY <1>1, EEIntro

(* implication form; the goal has an antecedent, which is a side
   hypothesis of the fact; the equation is written [](t = h) *)
THEOREM E2 == [](x = 0) => \EE h : [](h = <<0, 1>>)
<1>1. ASSUME NEW VARIABLE h PROVE [](x = 0) /\ [](<<x, 1>> = h) => [](h = <<0, 1>>)
  <2>1. x = 0 /\ <<x, 1>> = h => h = <<0, 1>>  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, EEIntro

(* two variables; the witness of the second one uses ENABLED *)
THEOREM E3 == \EE a, b : [](a = x) /\ [](b = ENABLED (x' # y))
<1>1. ASSUME NEW VARIABLE a, NEW VARIABLE b,
             [](a = x), [](b = ENABLED (x' # y))
      PROVE  [](a = x) /\ [](b = ENABLED (x' # y))
  BY <1>1, PTL
<1> QED BY <1>1, EEIntro

(* the body is an implication: its antecedent may be a hypothesis of the
   fact *)
THEOREM E4 == \EE h : [](x = 0) => [](h = 0)
<1>1. ASSUME NEW VARIABLE h PROVE [](h = x) /\ [](x = 0) => [](h = 0)
  <2>1. h = x /\ x = 0 => h = 0  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, EEIntro
====
stderr: All [0-9]+ obligations proved
