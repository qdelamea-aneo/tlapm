---- MODULE auxlib_level_define_test ----
(* An ACTION operator that is declared in a proof, and an INSTANCE in a
   DEFINE step.  For the instance Op(a) <- IF a' = 0 THEN 1 ELSE 0 the theorem
   is false if x changes. *)
EXTENDS Integers, TLAPS
VARIABLES x, y

THEOREM ASSUME NEW ACTION Op(_)
        PROVE  \EE h : h = 0 /\ [][x' # x /\ h' = Op(h)]_<<h, x>>
<1>. DEFINE H == INSTANCE AuxHistory WITH Init   <- LAMBDA u : 0,
                                          Update <- LAMBDA u, w, g : Op(g)
<1>. QED BY H!HistoryExists, AAElim
====
result: 3
stderr: Level error in instantiating module 'AuxHistory': .* substituted for 'Update' is 2
sany-rejects: Level error in instantiating module
