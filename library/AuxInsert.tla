----------------------------- MODULE AuxInsert -----------------------------
(***************************************************************************)
(* INSERTED STEPS, the general form: the number of steps to insert after   *)
(* each change of x may depend on the whole past and the whole future of   *)
(* x.  Modules AuxStuttering and AuxStutterSet are derived from this one;  *)
(* use them if they are enough.                                            *)
(*                                                                         *)
(* You give one constant operator:                                         *)
(*   Count(t, n)   the number of steps to insert after the n-th change of  *)
(*                 x, where t[0], t[1], ... are the successive values of x *)
(*                 (n = 0: before the first change).  A value that is not  *)
(*                 a natural number counts as 0.  If x stops changing      *)
(*                 after m changes, nothing is known about t[m+1], ...     *)
(*                                                                         *)
(* The theorem gives three variables: c counts the changes of x, t is the  *)
(* sequence of its values (it never changes), and s counts the steps that  *)
(* remain before x may change again.                                       *)
(*                                                                         *)
(* EXAMPLE.  One step before each change of x that is an increase:         *)
(*                                                                         *)
(*   I == INSTANCE AuxInsert WITH                                          *)
(*          Count <- LAMBDA t, n : IF t[n+1] > t[n] THEN 1 ELSE 0          *)
(*   \EE c, t, s : I!Steps(x, c, t, s)   BY I!StepsExist, AAElim           *)
(***************************************************************************)
EXTENDS AuxKernel
CONSTANT Count(_, _)

Number(t, n) == IF Count(t, n) \in Nat THEN Count(t, n) ELSE 0

StepsInit(t, s)    == s = Number(t, 0)
StepsNext(x, c, t, s) == \/ s = 0 /\ x' # x /\ s' = Number(t, c')
                         \/ s # 0 /\ x' = x /\ s' = s - 1
Steps(x, c, t, s)  == /\ Trace(x, c, t)                   (* from AuxKernel *)
                      /\ StepsInit(t, s)
                      /\ [][StepsNext(x, c, t, s)]_<<s, x>>
                      /\ [](s \in Nat)
                      /\ []<>(s = 0)

THEOREM StepsExist == \AA x : \EE c, t, s : Steps(x, c, t, s)
=============================================================================
