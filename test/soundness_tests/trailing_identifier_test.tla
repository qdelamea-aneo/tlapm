----------------------- MODULE trailing_identifier_test -----------------------

\* A trailing identifier is not part of the expression before it.  tlapm
\* discarded C, so Left was TRUE and the back-end proved the theorem.

Left == TRUE C

THEOREM Left = TRUE
BY DEF Left

=============================================================================
result: 3
stderr: line 6, character 15
stderr: Unexpected keyword THEOREM
sany-rejects: Encountered \"C\" at line 6, column 14
