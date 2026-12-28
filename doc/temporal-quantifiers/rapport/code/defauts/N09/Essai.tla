---- MODULE Essai ----
\* Theoreme faux : aucun etat suivant ne donne a x les valeurs 1 et 2.
EXTENDS Main, TLAPS
THEOREM J!CanBoth
  BY ExpandENABLED DEF J!CanBoth, J!Bar, Foo
====
