(** Leibniz operators.

    An operator is Leibniz in an argument if the value of its application is
    a function of the value of the argument in the current state: then equals
    can be substituted for equals there. `D(p) == p = 1` is Leibniz, and
    `D(p) == p' = 1` and `D(p) == ENABLED (x' # p)` are not.

    Whether a definition is Leibniz can depend on the operators that are
    passed to it: `Ap(op(_), p) == op(p)` is Leibniz in `p` where `op` is `+`,
    and not where `op` is `LAMBDA u : u'`. So the result for a definition is
    a condition on its operator parameters, and this condition is checked
    for each application of the definition, for the operators passed there.

    {b Invariant.} Let `D(p_0, ..., p_n) == e` be a definition for whose
    parameter `p_i` the condition is `If ps`. If each operator parameter
    `p_k`, for `k` in `ps`, stands for an operator that is Leibniz in all its
    arguments, then the value of `D(a_0, ..., a_n)` is a function

    - of the value of `a_i` in the current state, if `p_i` is not an operator
      parameter;
    - of the values in the current state of the applications of `a_i` if `p_i`
      is an operator parameter,

    the other arguments being the same. Nothing is said if one of these
    operators is not Leibniz, and nothing if the condition is `Never`.

    The functions of this module answer "not Leibniz" when they do not
    know. *)
open E_t


(** The condition under which an operator is Leibniz in an argument. *)
type condition =
    | Never  (** not Leibniz, or not known *)
    | If of int list
        (** if the parameters of the operator with these numbers, counted
            from 0 and in increasing order, stand for operators that are
            Leibniz in all their arguments. [If []]: always. *)

(** For each parameter, in order, when an operator is Leibniz in it. *)
type leibniz_args = condition array

(** [compute_subst cx e] is [e] with the property read by {!leibniz_args} and
    used by the other functions, on all definitions in the contexts of
    sequents. *)
val compute_subst : ctx -> expr -> expr

(** When the operator with the given definition is Leibniz in its arguments.
    This is not a property of its applications, for which there is
    {!are_leibniz_args}.
    @raise Invalid_argument if {!compute_subst} has not been applied. *)
val leibniz_args : defn -> leibniz_args

(** [are_leibniz_args cx op args]: for each of the arguments [args] of the
    application of [op], whether [op] is Leibniz in it, given the operators
    that are among [args]. A declared constant operator is Leibniz, a declared
    operator of another kind is not, and nothing is known about an operator
    parameter that is declared in [cx]. *)
val are_leibniz_args : ctx -> expr -> expr list -> bool list

(** Whether [e] can replace a parameter of an operator or of a module
    that is known to be Leibniz: [e] is an operator (a `LAMBDA` or the name
    of an operator) that is Leibniz in all its arguments, or not an operator
    but an expression. An operator for which this depends on an operator
    parameter declared in [cx] is not known to be Leibniz. *)
val is_leibniz : ctx -> expr -> bool
