---- MODULE Essai ----
\* Theoreme faux : I!D!1 est ENABLED (<<y'>> # <<y'>>).
EXTENDS TLAPS
VARIABLE y
I == INSTANCE A WITH v <- <<y>>
THEOREM I!D!1
  BY ExpandENABLED DEF I!En
====
