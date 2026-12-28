---- MODULE SearchPathKernel ----
EXTENDS AuxKernel
THEOREM \AA v : \EE c, t : Trace(v, c, t)
  BY EETrace
THEOREM \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
  BY EEInsert
====
