---- MODULE ExtendsScopeA ----
(* For extends_scope_test and extends_ambiguous_name_test. *)
EXTENDS Integers
CONSTANT c
VARIABLE x
LOCAL T == 1
Same == x + 1
Different == 1
A == x
---- MODULE ExtendsScopeInner ----
CONSTANT d
ASSUME Assumed == d > 0
THEOREM Positive == d > 0
BY Assumed
====
====
