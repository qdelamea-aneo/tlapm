---- MODULE search_path_test ----
(* A module is taken from the first directory -I that has it.  The library is
   the last one. *)
EXTENDS SearchPathWho, FiniteSetTheorems
THEOREM Who = "first"
  BY DEF Who
THEOREM Mine = "first"
  BY DEF Mine
====
command: mkdir -p "a b" && cp first/*.tla "a b"
command: ${TLAPM%% -I*} --toolbox 0 0 --nofp -I first -I second ${FILE}
command: ${TLAPM%% -I*} --toolbox 0 0 --nofp -I "a b" -I second ${FILE}
command: rm -rf "a b"
stderr: All 2 obligations proved
stderr: All 2 obligations proved
nostderr: status:failed
