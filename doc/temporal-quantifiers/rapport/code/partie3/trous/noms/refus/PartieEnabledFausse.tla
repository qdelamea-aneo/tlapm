---- MODULE PartieEnabledFausse ----
EXTENDS TLAPS
VARIABLE y
I == INSTANCE Mod WITH v <- y
THEOREM I!Couple!1
BY ExpandENABLED DEF I!Peut
====
