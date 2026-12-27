(* Dereferencing subexpression references.

Copyright (C) 2011  INRIA and Microsoft Corporation
*)
open E_t


(** The subexpression that the selectors name in the definition of an operator,
    applied to the arguments. `name` stands for the operator, and the next
    expression is its definition, both in the given context.
    @raise Failure if there is no such subexpression, or if TLAPM has rewritten
    the definition so that it cannot be found anymore *)
val resolve_bang:
    hyp Deque.dq -> name:expr -> expr ->
    expr list -> sel list -> expr
(* Whether the expression mentions one of the last hypotheses of its context,
of which the number is given. *)
val mentions_last: int -> expr -> bool
val is_badexp: expr -> bool
val badexp: expr

(** On the arguments that an operator of an instance `I(x) == INSTANCE M` gets
    in the instantiated definitions, before those that are written in `M`:
    they have no number. *)
val instance_argument: unit Property.pfuncs

(** On `CHOOSE f : f = [x \in S |-> e]`, which `Expr.Anon` makes of the recursive
    definition `f[x \in S] == e`. The subexpressions of the definition are those
    of the function `[x \in S |-> e]`. *)
val recursive_function: unit Property.pfuncs
