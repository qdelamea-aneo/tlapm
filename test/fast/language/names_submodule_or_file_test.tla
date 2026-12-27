---- MODULE names_submodule_or_file_test ----
(* NamesOne is a submodule of the extended module, where D is 2, and a file,
   where D is 1.  SANY takes the submodule here, but it does not always find
   such a submodule, and then it reads the file; so this is refused.  (With
   the SANY parser there is no doubt: the file is not read.) *)
EXTENDS NamesWithSubmodule, TLAPS
I == INSTANCE NamesOne
THEOREM I!D = 2
  BY DEF I!D
====
parser: tlapm
result: 3
stderr: there is a file with this name too
nostderr: status:proved
