---- MODULE module_names_test ----
(* Names that have, or could have, several meanings. *)
EXTENDS TLAPS
---- MODULE A ----
P == 1
H == 5
THEOREM T == P = 1
  BY DEF P
====
---- MODULE B ----
CONSTANT c
ASSUME H == c = 1
R == c
THEOREM T == c = 1
  BY H
====
---- MODULE N ----
LOCAL INSTANCE B WITH c <- 0
LOCAL I == INSTANCE B WITH c <- 0
S == I!R
====
(* H, T, and I!T are those of B, but not visible outside of N. *)
INSTANCE N
I == INSTANCE A
H == 7
P == 2
THEOREM T == P = 2
  BY DEF P
THEOREM I!P = 1 /\ P = 2 /\ H = 7
  BY DEF P, H, I!P
THEOREM I!P = 1
  BY I!T
---- MODULE Inner ----
D == P
THEOREM TD == D = 2
  BY DEF D, P
====
Later == 3
---- MODULE Q ----
(* The name Later of Q comes after the text of Inner. *)
EXTENDS Inner
THEOREM D = 2 /\ Later = 3
  BY TD DEF Later
====
====
nostderr: status:failed
