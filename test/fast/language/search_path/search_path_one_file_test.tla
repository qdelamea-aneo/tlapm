---- MODULE search_path_one_file_test ----
(* Only SANY reads the modules after the first one of the root file. *)
====
command: ${TLAPM%% -I*} --parser sany --toolbox 0 0 --nofp first/SearchPathOneFile.tla
stderr: All 1 obligation proved
nostderr: status:failed
