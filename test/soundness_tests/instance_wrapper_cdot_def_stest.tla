---- MODULE instance_wrapper_cdot_def_stest ----
(* \cdot under two levels of INSTANCE: R!I(v)!Chg is
   (x' = x /\ v' = v) \cdot (v' # v), that is v' # v.  It used to be a
   reference to the definition R!CdotWrapper (FALSE), which DEF expanded.
   The theorem is false: take a step that changes v. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
THEOREM NoChange == ~R!I(v)!Chg
BY DEF R!I!Chg, R!CdotWrapper
====
sany-rejects: Unknown operator: `R!CdotWrapper'
