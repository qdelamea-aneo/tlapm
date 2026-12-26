-------------- MODULE temp --------------
EXTENDS TLAPS


VARIABLE x


p1 == x'
a1 == x'


THEOREM (ENABLED CASE p1 -> a1 [] OTHER -> FALSE) =
    CASE p1 -> ENABLED a1 [] OTHER -> ENABLED FALSE
BY ENABLEDrewrites

================================================================================
