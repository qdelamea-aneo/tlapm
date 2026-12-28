---- MODULE search_path_library_test ----
(* There is no warning for the modules of the library. *)
EXTENDS AuxKernel, NaturalsInduction
THEOREM \AA v : \EE c, t : Trace(v, c, t)
  BY EETrace
====
stderr: All 2 obligations proved
nostderr: Warning: the module
