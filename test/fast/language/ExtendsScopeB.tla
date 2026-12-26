---- MODULE ExtendsScopeB ----
EXTENDS Integers
CONSTANT c, e
VARIABLES y, x
LOCAL T == 2
Same == x + 1
Different == 2
B == x
THEOREM TisTwo == T = 2
BY DEF T
====
