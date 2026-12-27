------------------------------ MODULE AuxKernel ------------------------------
(***************************************************************************)
(* AUXILIARY VARIABLES: overview, and the two axioms.                      *)
(*                                                                         *)
(* The Aux modules say that a variable with a given behavior EXISTS (\EE), *)
(* along each behavior that satisfies the condition of the theorem, for    *)
(* example Possible(v) => \EE p : ...; some theorems have no condition.    *)
(* They are used to prove refinements  Impl => \EE y : Spec(y)  when y is  *)
(* not a function of the variables of Impl.                                *)
(*                                                                         *)
(*   Use the module     when Spec needs                                    *)
(*   AuxHistory         something about the past                           *)
(*   AuxProphecy        a choice that Impl makes only later                *)
(*   AuxProphecyArray   several such choices, open at the same time        *)
(*   AuxStuttering      a fixed number of steps that Impl does not make    *)
(*   AuxStutterSet      one such step for each element of a finite set     *)
(*   AuxInsert          the general form of the two previous modules       *)
(*   AuxClock           a step at any time, also after Impl has stopped    *)
(*                                                                         *)
(* All are used in the same way (AuxHistory has a complete example):       *)
(*                                                                         *)
(*   H == INSTANCE AuxHistory WITH ...            what the variable does   *)
(*   \EE h : H!History(<<x, y>>, h)               it exists                *)
(*     BY H!HistoryExists, AAElim                                          *)
(*   SUFFICES ASSUME NEW VARIABLE h, H!History(<<x, y>>, h) PROVE Goal     *)
(*     BY ..., EEElim                             name it, and use it      *)
(*   \EE y : Spec(y)  BY ..., EEIntro             give the hidden variable *)
(*                                                                         *)
(* The rules EEIntro, EEElim, AAIntro and AAElim are explained in module   *)
(* TLAPS.  The theorems of all Aux modules are proved from these rules and *)
(* from the two theorems below, which are axioms: the pragmas EETrace and  *)
(* EEInsert accept these two formulas and no other.  The proofs are in the *)
(* modules Aux*_proofs.                                                    *)
(* You need the present module only to derive a new construction.          *)
(***************************************************************************)
EXTENDS Integers, TLAPS

(***************************************************************************)
(* TRACE.  c counts the changes of v, and t[n] is the value of v after its *)
(* n-th change.  t never changes: it contains the whole past and the whole *)
(* future of v.  If v changes only n times, nothing is said about t[n+1].  *)
(***************************************************************************)
Trace(v, c, t) == /\ c = 0
                  /\ [][v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
                  /\ [](v = t[c])

THEOREM TraceExists == \AA v : \EE c, t : Trace(v, c, t)

(***************************************************************************)
(* INSERT.  k steps that leave v unchanged are inserted before each step   *)
(* of the behavior; s counts those that remain.  k is evaluated when the   *)
(* count begins.  s never stops changing.                                  *)
(***************************************************************************)
Insert(v, k, s) == /\ s = k
                   /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                   /\ []<><<s = 0>>_s

THEOREM InsertExists == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
=============================================================================
