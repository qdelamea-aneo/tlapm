(** Leibniz operators.

    An operator is Leibniz in an argument if the value of its application is
    a function of the value of the argument in the current state: then equals
    can be substituted for equals there. `D(p) == p = 1` is Leibniz, and
    `D(p) == p' = 1` and `D(p) == ENABLED (x' # p)` are not.

    The functions of this module answer "not Leibniz" when they do not
    know. *)
open E_t


(** For each parameter, in order, whether an operator is Leibniz in it. *)
type leibniz_args = bool array

(** [compute_subst cx e] is [e] with the property read by {!leibniz_args} and
    {!is_leibniz_arg} on all definitions in the contexts of sequents. *)
val compute_subst : ctx -> expr -> expr

(** The arguments in which the operator with the given definition is Leibniz.
    @raise Invalid_argument if {!compute_subst} has not been applied. *)
val leibniz_args : defn -> leibniz_args

(** [is_leibniz_arg cx n i]: whether the operator `Ix n` of [cx] is Leibniz
    in the argument [i], counted from 0. A declared constant operator is
    Leibniz, a declared operator of another kind is not. *)
val is_leibniz_arg : ctx -> int -> int -> bool

(** Whether [e] can replace a parameter of an operator or of a module
    that is known to be Leibniz: [e] is an operator (a `LAMBDA` or the name
    of an operator) that is Leibniz in all its arguments, or not an operator
    but an expression. *)
val is_leibniz : ctx -> expr -> bool
