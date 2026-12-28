----------------------------- MODULE TrouRewrites -----------------------------
(* The pragma ENABLEDrewrites replaced ENABLED c by c.                        *)
EXTENDS TLAPS
LEMMA A == ASSUME NEW c PROVE (ENABLED c) = c           BY ENABLEDrewrites
LEMMA B == ASSUME NEW c PROVE (ENABLED c) \in BOOLEAN   BY ExpandENABLED
THEOREM FALSE
<1>1. \A c : c \in BOOLEAN  BY A, B
<1>2. {} \in BOOLEAN /\ {{}} \in BOOLEAN /\ {{{}}} \in BOOLEAN  BY <1>1
<1>3. {} # {{}} /\ {{}} # {{{}}} /\ {} # {{{}}}  OBVIOUS
<1>. QED BY <1>2, <1>3
================================================================================
