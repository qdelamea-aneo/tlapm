---- MODULE extends_repeated_variable_stest ----
(* ScopeBase and ScopeVariable declare the variable x.  If this were one
   variable in one place and two in another, FALSE could be proved. *)
EXTENDS ScopeDefinition, ScopeVariable, ScopeDefinitionUser, TLAPS
THEOREM FALSE
<1>1. ENABLED (DA' = 1 /\ DB' = 2)
  BY ExpandENABLED DEF DA, DB
<1>2. (DA = DB)'
  BY DAx, PTL DEF DA, DB
<1>3. (DA' = 1 /\ DB' = 2) => FALSE
  BY <1>2 DEF DA, DB
<1>4. ENABLED (DA' = 1 /\ DB' = 2) => ENABLED FALSE
  BY <1>3, ENABLEDrules
<1>5. ~ENABLED FALSE
  BY ExpandENABLED
<1>6. QED
  BY <1>1, <1>4, <1>5
====
