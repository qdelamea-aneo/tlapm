---- MODULE prover_stop_test ----
(* A prover that reaches its time limit is stopped, with its subprocesses, also
   if it ignores SIGHUP, as when tlapm runs under nohup, and SIGTERM. *)
EXTENDS TLAPS
THEOREM 1 = 2
BY SMTT(1)
====
command: ${TLAPM} --nofp --solver "sh ./prover.sh" ${FILE} || ! ps x -o args | grep '^sleep 97531'
stderr: 1/2 obligations failed
nostdout: sleep 97531
