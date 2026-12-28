---- MODULE search_path_kernel_test ----
(* A module of the user with the name AuxKernel gets no trust from its name:
   EETrace and EEInsert accept only the two formulas of the library, and a
   warning says that the file is another one. *)
====
command: ${TLAPM%% -I*} --toolbox 0 0 --nofp replaced/SearchPathKernel.tla
stderr: Warning: the module AuxKernel is read from the file replaced/AuxKernel.tla
stderr: reason:The rule EE(Trace|Insert) does not apply
stderr: reason:The rule EE(Trace|Insert) does not apply
stderr: 2/4 obligations failed
