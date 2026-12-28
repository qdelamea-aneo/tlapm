---- MODULE search_path_root_test ----
(* The module next to the root module comes before the one of the library. *)
====
command: ${TLAPM%% -I*} --toolbox 0 0 --nofp first/SearchPathRoot.tla
stderr: All 1 obligation proved
nostderr: status:failed
