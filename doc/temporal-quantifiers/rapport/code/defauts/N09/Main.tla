---- MODULE Main ----
EXTENDS A
Foo == x' = 1
---- MODULE U ----
EXTENDS A
Bar == x' = 2
CanBoth == ENABLED (Foo /\ Bar)
====
J == INSTANCE U WITH x <- x
====
