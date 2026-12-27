---- MODULE names_local_definition_test ----
(* The LOCAL definition H of NamesLocalSame cannot be named here, so it is
   always expanded, also if there is another H with the same text. *)
EXTENDS NamesSame, NamesLocalSame, TLAPS
THEOREM G = <<1>>
  BY DEF G
I == INSTANCE NamesLocalSame
THEOREM I!G = <<1>>
  BY DEF I!G
====
nostderr: status:failed
