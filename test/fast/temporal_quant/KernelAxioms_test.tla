---- MODULE KernelAxioms_test ----
(* The two closed axioms: EETrace proves the formula TRACE and EEInsert the
   formula INSERT, up to definitions and names of bound variables. *)
EXTENDS Integers, TLAPS

Trace(v, h, t) == /\ h = 0
                  /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>>
                  /\ [](v = t[h])

THEOREM TraceExists == \AA v : \EE h, t : Trace(v, h, t)
BY EETrace

THEOREM \AA w : \EE i : \EE u :
    i = 0 /\ [][~(w = w') /\ (i + 1 = i' /\ u' = u)]_<<i, u, w>> /\ [](u[i] = w)
BY EETrace

Insert(v, k, s) == /\ s = k
                   /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                   /\ []<><<s = 0>>_s

THEOREM InsertExists == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
BY EEInsert

(* the same with an antecedent, and <<s = 0>>_s written out *)
VARIABLE x
THEOREM x = 0 => \AA v, k : [](k \in (Nat \ {0})) =>
    \EE s : /\ s = k
            /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
            /\ []<><<0 = s>>_s
BY EEInsert

(* instances *)
THEOREM \EE h, t : Trace(<<x, x + 1>>, h, t)
BY TraceExists, AAElim
THEOREM ASSUME [](x + 1 \in Nat \ {0}) PROVE \EE s : Insert(x, x + 1, s)
<1>1. [](x + 1 \in Nat \ {0}) => \EE s : Insert(x, x + 1, s)
  BY InsertExists, AAElim
<1> QED BY <1>1, PTL
====
stderr: All [0-9]+ obligations proved
