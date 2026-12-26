---- MODULE smt_function_arguments_stest ----
(* The SMT encoding of a function of several arguments did not adapt the
   indices to the tuple that replaces them: y was read as the union. *)
EXTENDS TLAPS
THEOREM ASSUME NEW S, NEW T, NEW a \in S, NEW b \in T,
               NEW z, z \in {} \cup <<a, b>>
        PROVE  z \in [x \in S, y \in T |-> y][a, b]
  BY SMT
====
