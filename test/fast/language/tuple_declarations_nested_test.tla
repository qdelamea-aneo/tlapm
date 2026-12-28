---- MODULE tuple_declarations_nested_test ----
(* The domain of a declaration of a tuple contains another one. *)
EXTENDS TLAPS
CONSTANT S
THEOREM \A <<a, b>> \in {<<c, d>> \in S : c = 1} : a = a
  OBVIOUS
THEOREM \A <<a, b>> \in {<<c, d>> \in {1} \X {2} : c = 1}, e \in S : a = 1
  OBVIOUS
THEOREM {<<a, b>> \in {<<c, d>> \in S : FALSE} : TRUE} = {}
  OBVIOUS
THEOREM DOMAIN [<<a, b>> \in {<<d, c>> : <<c, d>> \in S} |-> a] = {<<d, c>> : <<c, d>> \in S}
  OBVIOUS
THEOREM ASSUME NEW x \in {1} \X {2}, \A <<a, b>> \in {<<c, d>> \in {x} : c = 1} : b = 3
        PROVE FALSE
  OBVIOUS
====
nostderr: status:failed
