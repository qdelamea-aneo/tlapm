(** Normal forms of the wrappers of `ENABLED` and `\cdot` (`Expr.Wrapper`). *)
open E_t


(** [is_settled cx e]: whether the wrapper [e], met while a module is
    instantiated, can remain a wrapper. Nothing in its body is still to be
    bound, by the wrapper or by an operator around it, in a way that the
    substitution of `INSTANCE` would spoil: the variables (and the
    expressions that can hide a variable) are where they are evaluated in the
    current state, or in the next state for the second argument of
    `\cdot`. *)
val is_settled : ctx -> expr -> bool

(** [normalize cx e]: all wrappers in the proof obligation [e], outside the
    bodies of definitions, are made clean, or written with the operator
    `ENABLED` or `\cdot`.

    A wrapper with body `B` (or `<<B1, B2>>`) is clean if `B` (`B1`) is a
    state-level expression and every part of `B2` that is not constant is
    under a prime. Then it equals

      \E v1, ..., vn:  B          \E v1, ..., vn:  B1 /\ B2

    which is how the back-ends and `Expr.Action.quantify` read every wrapper.
    So a wrapper that is not clean must not reach them. There is one after an
    operator of an instantiated module has been applied to an argument that
    is not constant and that reaches the body of the wrapper. For example,
    with `D(p) == ENABLED (x' = 0 /\ p' = 1)` in the module, `I!D(z)` is
    `\E x_1:  ENABLED (x_1 = 0 /\ z' = 1)`.

    The result has no level information, if [e] contains a wrapper. *)
val normalize : ctx -> expr -> expr
