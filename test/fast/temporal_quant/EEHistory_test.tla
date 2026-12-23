---- MODULE EEHistory_test ----
(* The rule EEHistory: accepted shapes. *)
EXTENDS Naturals, TLAPS
VARIABLES x, y
CONSTANT Op(_)

(* infix conjunctions *)
THEOREM H1 == \EE h : (h = x) /\ [][x' # x /\ h' = x]_<<h, x>>
BY EEHistory

(* bulleted lists, in the other order; the subscript is <<v, h>>; the
   change of v is written v # v'; equations are written t = h *)
THEOREM H2 == \EE h : /\ [][/\ <<x, y>> = h'
                            /\ <<x, y>> # <<x, y>>']_<<<<x, y>>, h>>
                      /\ 0 = h
BY EEHistory

(* the subscript <<h, x, y>> stands for <<h, <<x, y>>>>; the new value may
   mention h, primed variables, ENABLED and constant operators *)
THEOREM H3 == \EE h : /\ h = <<>>
                      /\ [][/\ <<x, y>>' # <<x, y>>
                            /\ h' = IF ENABLED (x' # y) /\ y' = y
                                      THEN Op(h) ELSE <<h, x', y>>]_<<h, x, y>>
BY EEHistory

(* through definitions, without DEF *)
v == <<x, y>>
Rec(h) == /\ h = Op(x)
          /\ [][v' # v /\ h' = h + 1]_<<h, v>>
THEOREM H4 == \EE h : Rec(h)
BY EEHistory

(* under an antecedent *)
THEOREM H5 == [](x = 0) => \EE h : Rec(h)
BY EEHistory
====
stderr: All [0-9]+ obligations proved
