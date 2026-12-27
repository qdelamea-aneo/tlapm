---- MODULE new_same_name_test ----
(* These declarations NEW c are not in the scope of each other. *)
EXTENDS TLAPS
THEOREM ASSUME NEW S PROVE \A c \in S : c \in S
<1>1. ASSUME NEW c \in S PROVE c \in S
  OBVIOUS
<1>2. ASSUME NEW c \in S, ASSUME NEW d \in S PROVE d \in S
      PROVE  c \in S
  OBVIOUS
<1>3. SUFFICES ASSUME NEW c \in S PROVE c \in S
  OBVIOUS
<1> QED
  OBVIOUS
THEOREM ASSUME ASSUME NEW c PROVE c = c, NEW c PROVE c = c
  OBVIOUS
c == 1
THEOREM c = 1
  BY DEF c
====
nostderr: status:failed
