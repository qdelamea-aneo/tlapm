---- MODULE cited_fact_capture_stest ----
(* A cited fact is trivial if it is in the context.  The comparison moved the
   fact to the context before c, where the index of c under the quantifier
   became that of u: the fact was found equal to \A u : u = u. *)
EXTENDS TLAPS
THEOREM FALSE
<1>1. \A u : u = u
  OBVIOUS
<1>2. ASSUME NEW c PROVE \A u : u = c
  BY (\A u : u = c)
<1>3. 1 = 0
  BY <1>2
<1> QED
  BY <1>3
====
