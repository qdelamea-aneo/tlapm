---- MODULE enabledrules_take_stest ----
(* TAKE c \in {x'} assumes something about the current step. *)
EXTENDS TLAPS
VARIABLE x

LEMMA \A c \in {x'} : ENABLED (x' # c) => ENABLED FALSE
<1> TAKE c \in {x'}
<1>1. (x' # c) => FALSE
  OBVIOUS
<1> QED BY <1>1, ENABLEDrules
====
