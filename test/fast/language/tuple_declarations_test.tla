---- MODULE tuple_declarations_test ----
EXTENDS Integers, TupleDeclarationsLib, TLAPS
(* Declarations of tuples in expressions, here and in an extended module. *)
CONSTANT S
THEOREM (\E <<a, b>> \in S : TRUE) => S # {}
OBVIOUS
THEOREM \A <<a, b>> \in {1} \X {2} : a < b
OBVIOUS
THEOREM \E <<a, b>> \in {1} \X {2} : a = 1
OBVIOUS
THEOREM {<<a, b>> \in {1} \X {2} : a = b} = {}
OBVIOUS
THEOREM Diff[<<3, 1>>] = 2
BY DEF Diff
THEOREM Lib == \A p \in Pairs : p[1] = p[2]
BY DEF Pairs
====
stderr: All [0-9]+ obligations proved
