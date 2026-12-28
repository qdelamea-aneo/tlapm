---- MODULE search_path_one_file_test ----
(* Only SANY reads the modules after the first one of a file.  The order of
   their EXTENDS decides what OneFileName means. *)
EXTENDS OneFile
THEOREM OneFileName = "Z"
  BY DEF OneFileName
====
---- MODULE OneFileA ----
OneFileName == "A"
====
---- MODULE OneFileZ ----
OneFileName == "Z"
====

---- MODULE OneFile ----
EXTENDS OneFileZ, OneFileA
====
command: ${TLAPM%% -I*} --parser sany --toolbox 0 0 --nofp ${FILE}
stderr: All 1 obligation proved
nostderr: status:failed
