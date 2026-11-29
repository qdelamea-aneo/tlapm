------------------------- MODULE CounterRefinement -------------------------
(***************************************************************************)
(* Refinement  VerusCounter => Counter, stated in TLA+ with the Verus      *)
(* machine imported as *uninterpreted* operators.                          *)
(*                                                                         *)
(*   VInit(_), VNext(_,_)  : init / next of the Verus machine (spec fns    *)
(*                           `plain::init`, `plain::next` in counter.rs).  *)
(*   VX(_)                 : refinement mapping = field `x` of the Verus   *)
(*                           state, seen as a TLA+ value.                  *)
(*   s                     : the Verus state, an opaque TLA+ value.        *)
(*                                                                         *)
(* TLAPS cannot prove InitRef / StepRef on its own: the meaning of VInit,  *)
(* VNext and VX lives in the SMT encoding produced by Verus. Those two     *)
(* obligations are discharged outside TLAPS by linking both SMT encodings  *)
(* (see ../smt). The temporal theorem is then proved by TLAPS (PTL).       *)
(***************************************************************************)
EXTENDS Naturals, TLAPS

CONSTANTS VInit(_), VNext(_, _), VX(_)
VARIABLE s

A == INSTANCE Counter WITH x <- VX(s)

VSpec == VInit(s) /\ [][VNext(s, s')]_s

\* First-order obligation O1 (initial condition).
THEOREM InitRef == VInit(s) => A!Init
  BY SMT DEF A!Init  \* fails in TLAPS alone -- closed by the SMT link

\* First-order obligation O2 (step simulation, stuttering included).
THEOREM StepRef == VNext(s, s') => A!Next \/ UNCHANGED VX(s)
  BY SMT DEF A!Next  \* fails in TLAPS alone -- closed by the SMT link

\* Temporal refinement: uses O1 and O2 as facts, PTL does the rest.
THEOREM Refinement == VSpec => A!Spec
<1>1. VInit(s) => A!Init
  BY InitRef
<1>2. [VNext(s, s')]_s => [A!Next]_(VX(s))
  BY StepRef
<1>. QED  BY <1>1, <1>2, PTL DEF VSpec, A!Spec
=============================================================================
