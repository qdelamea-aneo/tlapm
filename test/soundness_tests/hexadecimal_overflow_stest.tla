---- MODULE hexadecimal_overflow_stest ----
(* \h7FFFFFFFFFFFFFFF was read modulo 2^63, as -1. *)
EXTENDS Integers
THEOREM \h7FFFFFFFFFFFFFFF = -1
OBVIOUS
====
