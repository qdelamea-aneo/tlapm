---- MODULE fingerprint_instance_sequent_test ----
(* The theorem T1 of the instance is valid, and T2 is not.  They are not known
for arguments with primes, so citing them requires to prove them, and the
second proof must not reuse the result of the first one.
*)

EXTENDS TLAPS

---- MODULE InnerModule ----
VARIABLES u, v
THEOREM T1 == ASSUME v = 1 PROVE v = 1
OMITTED
THEOREM T2 == ASSUME u = 1 PROVE v = 1
OMITTED
============================

VARIABLES q, r

Inner(w, z) == INSTANCE InnerModule WITH v <- w, u <- z

THEOREM TRUE /\ q = q
BY Inner(q', r')!T1 DEF Inner!T1

THEOREM TRUE /\ q = q
BY Inner(q', r')!T2 DEF Inner!T2

====================================
\* SANY rejects the primes in the arguments.
parser: tlapm
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/4 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/4 obligations failed
