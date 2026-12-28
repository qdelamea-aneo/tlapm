---------------------------- MODULE OuvertCapture ----------------------------
(* Not corrected in the version described by the report (commit 2cd28190).     *)
EXTENDS TLAPS
THEOREM FALSE
<1>1. \A u : u = u                       OBVIOUS
<1>2. ASSUME NEW c PROVE \A u : u = c    BY (\A u : u = c)
<1>3. 1 = 0                              BY <1>2
<1>. QED BY <1>3
================================================================================
