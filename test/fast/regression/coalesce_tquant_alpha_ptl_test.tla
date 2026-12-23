---- MODULE coalesce_tquant_alpha_ptl_test ----

\* PTL abstracts a formula \EE or \AA as a propositional variable.
\* The name of the variable does not depend on the names of the bound
\* variables.

EXTENDS TLAPS

VARIABLE y

THEOREM (\EE h : [](h = y)) => (\EE k : [](k = y))
BY PTL

THEOREM [](\AA h : <>(h = y)) => (\AA k : <>(k = y))
BY PTL

THEOREM ASSUME NEW c
        PROVE  (\EE h, g : [](h = c /\ g = y)) /\ [](y = c)
               => (\EE k, l : [](k = c /\ l = y))
BY PTL

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
