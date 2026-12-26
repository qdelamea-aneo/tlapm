---- MODULE instance_all_pragmas_test ----
(* The pragmas of TLAPS used through an instance (T!P is an operator with
   another name than P). Every theorem is false, and each is what its pragma
   would prove if the side conditions of the pragma were not checked, or if
   the pragma were taken for a proof. *)
EXTENDS Naturals
T == INSTANCE TLAPS
VARIABLE x

(* provers *)
THEOREM x' = x BY T!SMT
THEOREM x' = x BY T!Zenon
THEOREM x' = x BY T!Isa
THEOREM x' = x BY T!Z3
THEOREM x' = x BY T!SMTT(5)
THEOREM x' = x BY T!Trivial
THEOREM x = 0 => [](x = 0) BY T!PTL

(* the operators ENABLED and \cdot *)
THEOREM ENABLED (x' = 0) => FALSE BY T!ExpandENABLED
THEOREM ((x' = 1) \cdot (x' = 2)) => x' = 1 BY T!ExpandCdot
THEOREM ENABLED (x' = 0) => FALSE BY T!ExpandENABLED, T!AutoUSE
THEOREM ENABLED (x' = 0) => FALSE BY T!Lambdify
THEOREM ENABLED (x' = 0 /\ x' = 1) <=> (ENABLED (x' = 0) /\ ENABLED (x' = 1))
  BY T!ENABLEDaxioms
THEOREM ENABLED (x' = 0 /\ x' = 1) BY T!ENABLEDrewrites
THEOREM ASSUME x' = 1, (x' = 0) => FALSE
        PROVE  ENABLED (x' = 0) => ENABLED FALSE
  BY T!ENABLEDrules
THEOREM ASSUME ASSUME NEW CONSTANT c PROVE c' = c
        PROVE  x' = x
  BY T!LevelComparison

(* the temporal quantifiers *)
THEOREM \EE h : [](h = 0) /\ [](h = 1) BY T!EEIntro
THEOREM (\EE h : [](h = 0) /\ [](h = x)) => [](x = 1) BY T!EEElim
THEOREM \AA h : [](h = 0) BY T!AAIntro
THEOREM (\AA h : [](h = 0) \/ [](x = 0)) => [](x = 1) BY T!AAElim
THEOREM \EE h : h = 0 /\ [][h' = h + 1]_x BY T!EEHistory
THEOREM \EE t : t = FALSE /\ [][t' = ~t]_t /\ []<><<t' = t>>_t BY T!EEClock
THEOREM \EE t : t = FALSE /\ [][t' = ~t /\ t]_<<t, x>> /\ []<><<t' = ~t>>_t
  BY T!EEPace
THEOREM \EE p : [](p = 0) /\ [](p = 1) BY T!EEProphecy
====
stderr: 23/47 obligations failed
