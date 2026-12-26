(* Coalescing of formulas.

Coalescing transforms a formula to
a satisfying-equivalent formula.
Coalescing non-Leibniz formulas into
Leibniz formulas. The resulting
formulas can then be used in
first-order theorem provers.

Copyright (C) 2013  INRIA and Microsoft Corporation
*)
open Expr.T


(* Replace an expression by a propositional variable whose name identifies
the expression up to renaming of its bound variables. The declarations of the
context are identified by their names, which have to be unique (see
`unique_hyp_name`). *)
val coalesce: ctx -> expr -> expr
val coalesce_modal: ctx -> expr -> expr

(* Put the kind of each declaration, or the level of the definition, in its
name. *)
val rename_with_kind: ctx -> expr -> expr

(* `may_refer_to cx e pos` tells whether the expression `e` may depend on the
declaration at position `pos` of the context `cx`, counted from the front:
the declaration occurs in `e`, or `e` uses a definition that is not constant,
or a declared state, action or temporal operator, that is declared after
position `pos`.
*)
val may_refer_to: ctx -> expr -> int -> bool

(* Names of declarations in use. *)
type names = (string, unit) Hashtbl.t

(* Return the name, or a variant of it that is not in use, and record it. *)
val unique_name: names -> string -> string
val set_hyp_name: hyp -> string -> hyp

(* Give to a declaration a name that is not in use. *)
val unique_hyp_name: names -> hyp -> hyp

(* Whether the expression has the same value in all states: it has level 0
and mentions no parameter of a `LAMBDA` that is outside the expression. The
expression has level information. *)
val is_rigid: ctx -> expr -> bool

(* Whether the argument of an application is an operator, other than a
`LAMBDA`, that is not known to be Leibniz. *)
val is_non_leibniz_operator: ctx -> expr -> bool
