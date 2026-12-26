---- MODULE step_at_bound_variable_stest ----
(* The symbol @, the right-hand side of the previous step, was put under a
   binder without a change of its indices: it was read as B.  SANY accepts it
   only at the left of the relation. *)
EXTENDS TLAPS
CONSTANTS A, B
THEOREM (B = 5) => (A = 5)
<1>1. SUFFICES ASSUME B = 5 PROVE A = 5
  OBVIOUS
<1>2. A = A
  OBVIOUS
<1>3. {i \in {5} : @ = i} = {5}
  BY <1>1
<1>4. 5 \in {i \in {5} : A = i}
  BY <1>3
<1> QED
  BY <1>4
====
sany-rejects: @ used where its meaning is not defined
