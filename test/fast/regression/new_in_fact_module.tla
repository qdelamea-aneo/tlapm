---- MODULE new_in_fact_module ----
(* This module is not a test. *)
EXTENDS TLAPS
LEMMA La == ASSUME NEW VARIABLE x PROVE x = x
  OBVIOUS
====
