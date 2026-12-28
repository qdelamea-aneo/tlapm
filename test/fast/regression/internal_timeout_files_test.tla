---- MODULE internal_timeout_files_test ----
(* If the time is over before the obligation is written, the temporary files
   for the prover are removed. *)
EXTENDS Integers, TLAPS
D(x) == <<x, x, x, x, x, x>>
THEOREM D(D(D(D(99999)))) = 1
  BY Zenon DEF D
THEOREM D(D(D(D(99999)))) = 1
  BY Isa DEF D
====
command: rm -rf .tlacache/internal_timeout_files_test.tlaps
command: ${TLAPM} --toolbox 0 0 --nofp --stretch 0.01 ${FILE}
command: cd .tlacache/internal_timeout_files_test.tlaps && ls >&2
stderr: internal timeout
stderr: internal timeout
stderr: 2/4 obligations failed
stderr: fingerprints
nostderr: tlapm_
