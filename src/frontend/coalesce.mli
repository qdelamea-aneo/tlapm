(** Coalescing: expressions that a back-end cannot represent, such as modal
    ones for a first-order prover, are replaced by symbols.

    A symbol identifies the expression that it replaces. If the obligation with
    the symbols is valid for all their interpretations, then the original one
    is valid: the interpretation that gives to each symbol the meaning of its
    expression is one of them. This requires that two expressions get the same
    symbol only if they have the same meaning, that a symbol is applied only to
    arguments of which the expression is a function, and that a symbol does
    not occur in the scope of a variable on which it depends.

    Copyright (C) 2013  INRIA and Microsoft Corporation
*)
open Expr.T


(** Replace all modal expressions of an obligation by symbols, applied to the
    constants that occur in them. The names of the declarations are made
    different (see {!unique_hyp_name}). An assumption that cannot be
    translated is dropped, with a warning. If the goal cannot be translated,
    the result is a sequent that is not provable. [e] has the information of
    `Expr.SubstOp.compute_subst`. *)
val coalesce_modal : ctx -> expr -> expr

(** Remove `Unprimable` from the constant expressions. It marks the value of
    an expression in the current state, which is the value of the expression
    if it is constant. *)
val unmark_constants : ctx -> expr -> expr

(** Replace an expression by a propositional variable whose name identifies
    the expression up to renaming of its bound variables. The declarations of
    the context are identified by their names, which have to be different (see
    {!unique_hyp_name}). *)
val coalesce : ctx -> expr -> expr

(** Put the kind of each declaration, or the level of the definition, in its
    name. To be done first: after the primes have been distributed (see
    `Symbol_commute`), a prime can stand on the name of an operator, and the
    levels cannot be computed any more. *)
val rename_with_kind : ctx -> expr -> expr

(** [may_refer_to cx e pos]: whether the expression [e] may depend on the
    declaration at position [pos] of the context [cx], counted from the front:
    the declaration occurs in [e], or [e] uses a definition that is not
    constant, or a declared state, action or temporal operator, that is
    declared after position [pos]. *)
val may_refer_to : ctx -> expr -> int -> bool

(** Whether the argument of an application is an operator, other than a
    `LAMBDA`, that is not known to be Leibniz. *)
val is_non_leibniz_operator : ctx -> expr -> bool


(** {2 Names of declarations} *)

(** Names in use. *)
type names = (string, unit) Hashtbl.t

val set_hyp_name : hyp -> string -> hyp

(** Give to a declaration a name that is not in use, and record it. The names
    of facts, instances and back-end pragmas are not changed. *)
val unique_hyp_name : names -> hyp -> hyp
