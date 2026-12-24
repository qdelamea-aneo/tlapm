---- MODULE instance_wrapper_let_stest ----
(* ENABLED under two levels of INSTANCE, the outer one in a LET: the
   definitions of a LET are expanded without being cited, and the ENABLED
   of K!I(v)!En used to be expanded with them, to the dummy definition
   EnabledWrapper (FALSE) of the module TLAPS.  No DEF was needed.
   The theorem is false: K!I(v)!En is
   ENABLED <<x' = ~x /\ v' = v>>_<<x, v>>, which is true when x = TRUE. *)
EXTENDS TLAPS
VARIABLES x, v
THEOREM NotEn == ~(LET K == INSTANCE WrapMidT IN K!I(v)!En)
OBVIOUS
====
sany-rejects: Substitution not yet implemented: instantiated ENABLED
