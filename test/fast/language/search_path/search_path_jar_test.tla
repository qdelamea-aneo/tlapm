---- MODULE search_path_jar_test ----
(* The first extended module defines JarName, also in a module of a jar.
   Here a directory stands for the jar. *)
EXTENDS SearchPathJar
THEOREM JarName = "Z"
  BY DEF JarName
====
command: ${TLAPM%% -I*} --parser sany --toolbox 0 0 --nofp --module-jar jar ${FILE}
stderr: All 1 obligation proved
nostderr: status:failed
