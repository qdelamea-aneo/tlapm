---- MODULE auxlib_local_definition_stest ----
(* The LOCAL definition Trace of ScopeLocal is not the one that the library
   module AuxInsert uses, which is that of AuxKernel. *)
EXTENDS AuxKernel, ScopeLocal, AuxInsert
THEOREM FALSE
<1>1. ASSUME NEW VARIABLE c, NEW VARIABLE t, NEW VARIABLE s
      PROVE  ~Steps(0, c, t, s)
  BY DEF Steps, Trace
<1>2. \EE c, t, s : Steps(0, c, t, s)
  BY StepsExist, AAElim
<1>3. QED
  BY <1>1, <1>2, EEElim
====
