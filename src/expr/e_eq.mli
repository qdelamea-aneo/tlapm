(** Equality of expressions up to the names of bound variables.

    The annotations of the nodes of the syntax tree are not compared, nor are
    parentheses, the visibility and the time of facts, and the proof methods
    of `With` and of back-end pragmas. A shape or a kind that differs makes
    two declarations different. The components of records are compared in any
    order.

    Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open E_t


val expr : expr -> expr -> bool

(** [earlier_expr k e f]: whether [e] equals [f], where the context of [f] is
    that of [e] with [k] more hypotheses at the end. *)
val earlier_expr : int -> expr -> expr -> bool

val exprs : expr list -> expr list -> bool
val bounds : bounds -> bounds -> bool
val defn : defn -> defn -> bool
val sequent : sequent -> sequent -> bool
val hyp : hyp -> hyp -> bool

(** Equality of definitions that makes them interchangeable, also for the names
    of their subexpressions: labels, the names of `LET` definitions, and the
    order of the components of records are compared too. *)
val same_text : defn -> defn -> bool


(** Whether two free identifiers correspond to each other. [~depth] is the
    number of declarations around the occurrences within the expressions that
    are compared, so that the identifier `Ix i` is the one with the index
    [i - depth] in the context of the expression. An identifier that is bound
    within one of the expressions corresponds only to the one bound at the
    same place in the other. *)
type identifiers = depth:int -> int -> int -> bool

(** Equality up to a correspondence of the free identifiers. The function is
    applied to the pairs of free identifiers, from left to right, until it
    answers [false]. *)
val expr_with : identifiers -> expr -> expr -> bool
