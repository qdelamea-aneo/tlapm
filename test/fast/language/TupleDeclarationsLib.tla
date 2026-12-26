---- MODULE TupleDeclarationsLib ----
LOCAL INSTANCE Integers
Pairs == {<<a, b>> \in Int \X Int : a = b}
Diff == [<<a, b>> \in Int \X Int |-> a - b]
====
