----------------------- MODULE trailing_identifier_test -----------------------

\* A trailing identifier is not part of the expression before it.  tlapm
\* discarded C, so Left was TRUE and the back-end proved the theorem.

Left == TRUE C

THEOREM Left = TRUE
BY DEF Left

=============================================================================
result: 3
stderr: Unexpected identifier C
sany-rejects: Encountered \"C\" at line 6, column 14
