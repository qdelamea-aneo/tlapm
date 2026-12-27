---- MODULE NamesHidden ----
(* For names_extends_same_instance_test. *)
CONSTANT c
LOCAL H == <<c>>
D == <<H, 1>>
THEOREM T == D[2] = 1
OMITTED
====
