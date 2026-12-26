---- MODULE step_error_context_test ----
(* The TAKE step does not match the goal.  The goal was then moved to another
   context without adapting it, and tlapm stopped with an internal error. *)
CONSTANT P(_)
THEOREM \A x : P(x)
<1> TAKE x \in {}
<1> QED
  OBVIOUS
====
stderr: obligations failed
nostderr: ending abnormally
