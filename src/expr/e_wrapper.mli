(** The forms of `ENABLED` and `\cdot` that module instantiation produces.

    `ENABLED A` and `A \cdot B` of an instantiated module are rewritten
    before the substitution is applied (Specifying Systems, Section 17.8):
    the occurrences of the variables of the module that these operators bind
    are replaced by the parameters of a `LAMBDA`. The results, "wrappers",
    are

      $EnabledWrapper(LAMBDA v1, ..., vn:  B)
      $CdotWrapper(LAMBDA v1, ..., vn:  <<B1, B2>>)

    {b Meaning.} The parameters are constants, and the wrappers denote

      \E v1, ..., vn:  ENABLED B
      \E v1, ..., vn:  B1 \cdot B2

    So a prime that is left in `B` is bound by the wrapper, an expression
    that is not under a prime in `B` or `B1` is evaluated in the current
    state, an expression under a prime in `B1` and one that is not under a
    prime in `B2` in the intermediate state, and an expression under a prime
    in `B2` in the next state. (The body of the second wrapper is a pair, not
    a conjunction, because this reading needs the two arguments.)

    Only the variables of the module are replaced by parameters, because
    `INSTANCE` replaces them by state functions, into which the operators do
    not distribute. Whatever else can be given a value that is not constant
    later (a parameter of the enclosing definition, a constant of the module,
    which a parametrized `INSTANCE` can replace by a parameter, a definition
    that is not expanded) remains as it is written, with its prime.

    {b The operators} are not defined anywhere: their meaning is known only
    to the functions that rewrite them, and for everything else they are
    uninterpreted. Their names contain a character that no identifier of a
    TLA+ module can contain, so no declaration or definition can be taken
    for them, and `Expr.Anon` never binds them to a declaration. *)
open E_t


type t = {
    enabled : bool ;  (** `ENABLED`, otherwise `\cdot` *)
    params : (Util.hint * shape) list ;
    body : expr ;
    shifted : bool ;
        (** Whether the indices in the body count the parameters. This is
            always the case, except within the function that produces the
            wrappers (`Expr.Action.lambdify`). *)
}

(** The wrapper that an expression is, if it is one. *)
val of_expr : expr -> t option

(** Whether the expression is a wrapper. *)
val is_wrapper : expr -> bool

(** Whether the string is the name of one of the two operators. *)
val is_name : string -> bool

(** The level of the application of the operator with the given name to an
    argument of constant level. *)
val level_of_name : string -> int option

(** [make ~enabled params body]: the expression, for a body whose indices
    count the parameters. *)
val make : enabled:bool -> (Util.hint * shape) list -> expr -> expr

(** The context of the body, for a wrapper in the given context. The
    parameters are declared as constants. *)
val context : ctx -> t -> ctx

(** [with_body e body]: the wrapper [e] with another body.
    @raise Invalid_argument if [e] is not a wrapper *)
val with_body : expr -> expr -> expr

(** The two arguments of `\cdot`, from the body of its wrapper. *)
val cdot_parts : expr -> (expr * expr) option

(** [to_operator w e]: the wrapper [w], which is the expression [e], written
    with the operator `ENABLED` or `\cdot`: `\E v1, ..., vn:  ENABLED B`. This
    is its meaning in all cases.
    @raise Failure if the body of a `\cdot` wrapper is not a pair *)
val to_operator : t -> expr -> expr


(** {2 Intermediate form}

    `Expr.Action.lambdify` first applies the operators `ENABLED` and `\cdot`
    themselves to a `LAMBDA` whose first parameter has a reserved name, and
    whose body does not count the parameters. *)

(** The reserved name. *)
val unshifted : string

(** {2 Names} *)

val enabled_name : string
val cdot_name : string

(** Whether a definition with this name, possibly prefixed by names of
    instances (`R!I!...`), could be confused with a wrapper by a reader of
    the module: `EnabledWrapper`, `CdotWrapper`, or the internal names. Such a
    definition is an ordinary one for tlapm. As a precaution, the rules for
    temporal quantifiers do not expand it and `DEF` does not cite it. *)
val is_reserved : string -> bool
