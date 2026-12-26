---- MODULE KernelAxioms_refused_test ----
(* EETrace and EEInsert accept nothing but the formulas TRACE and INSERT.
   Each theorem has one obligation, which must fail. *)
EXTENDS Integers, TLAPS
VARIABLE x

Trace(v, h, t) == /\ h = 0
                  /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>>
                  /\ [](v = t[h])
Insert(v, k, s) == /\ s = k
                   /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                   /\ []<><<s = 0>>_s

(* an instance: use AAElim *)
THEOREM \EE h, t : Trace(x, h, t)
BY EETrace

(* the variables in another order *)
THEOREM \AA v : \EE t, h : Trace(v, h, t)
BY EETrace

(* the other formula *)
THEOREM \AA v : \EE h, t : Trace(v, h, t)
BY EEInsert

(* false: h counts by 2 only if v changes at least once *)
THEOREM \AA v : \EE h, t :
   /\ h = 0
   /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>>
   /\ [](v = t[h]) /\ <>(h = 2)
BY EETrace

(* false: k may be 0 in the first state and not a number later *)
THEOREM \AA v, k : [](k \in Nat) => \EE s : Insert(v, k, s)
BY EEInsert

(* false: without the hypothesis on k *)
THEOREM \AA v, k : \EE s : Insert(v, k, s)
BY EEInsert

(* false: the copies are counted from another state *)
THEOREM \AA v, k : [](k \in Nat \ {0}) => \EE s :
   /\ s = k
   /\ [][IF s = 0 THEN s' = k ELSE v' = v /\ s' = s - 1]_<<s, v>>
   /\ []<><<s = 0>>_s
BY EEInsert
====
stderr: The rule EETrace does not apply: the goal
stderr: is not the formula TRACE, which is
stderr: The rule EEInsert does not apply: the goal
stderr: is not the formula INSERT, which is
stderr: 7/[0-9]+ obligations failed
