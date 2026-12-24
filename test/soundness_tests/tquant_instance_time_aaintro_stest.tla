---- MODULE tquant_instance_time_aaintro_stest ----
(* The theorem is false: take v = 1 in the first state and v = 0 later.
   The step <1> QED is a correct use of AAIntro.  What must fail is
   <1>1, proved by PTL from the instance for v of InstTimeD!L, whose
   nested hypothesis c = 1 kept the time "always" of the constant
   module. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
Q(v) == INSTANCE InstTimeD WITH c <- v
THEOREM Lem == \AA v : (v = 1) => <>[](v = 1)
<1>1. ASSUME NEW VARIABLE v PROVE (v = 1) => <>[](v = 1)
  BY Q(v)!L, PTL
<1> QED BY <1>1, AAIntro
====
