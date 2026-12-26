---- MODULE define_instance_test ----
(* A module that is instantiated only inside a proof is loaded too. *)
EXTENDS TLAPS
VARIABLE x

THEOREM x = 1 => \E v : x = v
<1> DEFINE I == INSTANCE define_instance_module WITH c <- x
<1>1. x = 1 => I!Eq(1)
  BY DEF I!Eq
<1> QED BY <1>1 DEF I!Eq
====
sany-rejects: INSTANCE in a DEFINE proof step is not supported
