-------------------------- MODULE OperatorArgument --------------------------
(* Reduction of EWD998_proof: Sum(f, S) == FoldFunctionOnSet(+, 0, f, S)    *)
(* passes the operator + to a definition. The two sides of the goal are     *)
(* Sum(counter', Node), given by the step <3>1 (line 168), and              *)
(* Sum(counter, Node)', which is in the goal Inv' of the QED at line 174.   *)
EXTENDS Integers, TLAPS
VARIABLE f
Twice(op(_,_), a) == op(a, a)
Double(a) == Twice(+, a)

THEOREM Double(f') = Double(f)'
OBVIOUS
THEOREM Double(f') = Double(f)'
BY DEF Double, Twice
THEOREM ASSUME f' = f PROVE Double(f') = Double(f)
OBVIOUS
=============================================================================
