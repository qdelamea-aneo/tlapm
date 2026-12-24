---- MODULE WitnessSearch_test ----
(* The search for witness variables of EEIntro and AAElim in a context
   with many declared variables and several bound variables: the number
   of lists of distinct variables is large (12 * 11 * 10 * 9 for T1), but
   the body of the formula determines the witnesses. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM T1 == ASSUME NEW VARIABLE v1, NEW VARIABLE v2, NEW VARIABLE v3, NEW VARIABLE v4,
                     [](v1 = 0), [](v2 = 1), [](v3 = 2), [](v4 = 3)
              PROVE  \EE h1, h2, h3, h4 : [](h1 = 0) /\ [](h2 = 1) /\ [](h3 = 2) /\ [](h4 = 3)
BY EEIntro

(* the witnesses in another order than their declarations; conjuncts that
   relate two bound variables; a bound variable that does not occur *)
THEOREM T2 == ASSUME NEW VARIABLE v1, NEW VARIABLE v2, NEW VARIABLE v3, NEW VARIABLE v4,
                     NEW VARIABLE v5, NEW VARIABLE v6,
                     [](v6 = a1), [](v5 = v6), [](v1 = v5), [](v3 = <<v1, v2>>),
                     [](v2 = 0)
              PROVE  \EE h1, h2, h3, h4, h5, h6 :
                        /\ [](h1 = a1) /\ [](h2 = h1) /\ [](h3 = h2)
                        /\ [](h4 = 0) /\ [](h5 = <<h3, h4>>)
BY EEIntro

(* witnesses among the variables of the module *)
THEOREM T3 == ASSUME [](a8 = a7), [](a7 = a6), [](a6 = a5), [](a5 = 0)
              PROVE  \EE h1, h2, h3, h4 : [](h1 = h2) /\ [](h2 = h3) /\ [](h3 = h4) /\ [](h4 = 0)
BY EEIntro

P(b1, b2, b3, b4) == [](b1 = a1) /\ [](b2 = b1) /\ ENABLED (b3' # b4')

THEOREM T4 == ASSUME NEW VARIABLE v1, NEW VARIABLE v2, NEW VARIABLE v3, NEW VARIABLE v4,
                     \AA b1, b2, b3, b4 : P(b1, b2, b3, b4)
              PROVE  P(v3, v1, v4, v2)
BY AAElim

(* the instance is not a conjunction *)
THEOREM T5 == ASSUME NEW VARIABLE v1, NEW VARIABLE v2, NEW VARIABLE v3, NEW VARIABLE v4,
                     \AA b1, b2, b3, b4 : P(b1, b2, b3, b4) => [](b4 = b3)
              PROVE  P(v3, a8, v4, a7) => [](a7 = v4)
BY AAElim
====
stderr: All [0-9]+ obligations proved
