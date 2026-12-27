(** Levels of expressions.

    0: constant, 1: state function or predicate, 2: action, 3: temporal
    formula. The level of an operator is that of its application to constants.
    A parameter of a `LAMBDA` or of a definition has level 0, although it can
    stand for an expression of any level (see `Expr.Rigid`).

    The value of an expression of level 0 is the same in all states, that of
    level 1 depends only on the current state, and that of level 2 only on
    the current state and the next one. *)
open Property

open E_t


(** {2 Computation} *)

(** Annotate an expression and all its parts with their levels. Annotations
    that are present are used: see {!recompute_level}.
    @raise Failure if an operator is applied to an argument of a level that it
      does not allow, for example a prime to an action, or if a construct is
      not supported (recursive definitions, declarations of tuples) *)
val compute_level : ctx -> expr -> expr

(** Remove all annotations. *)
val rm_expr_level : ctx -> expr -> expr

(** Compute the levels without using the annotations that are present. They
    are stale if a subexpression, or a definition of the context, has been
    replaced. *)
val recompute_level : ctx -> expr -> expr

(** The level of an expression, computed if the expression has none. *)
val level_of : ctx -> expr -> int

(** An expression in which the level can be stored when it is computed as part
    of another expression, so that it is not computed again. The context is
    stored too, see {!releasing_contexts}. *)
val newcache : expr -> expr

(** [releasing_contexts f] is [f ()]. All levels and contexts that are stored in
    expressions (see {!newcache}) are forgotten when it returns or raises an
    exception. This changes no result, only how often a level is computed.
    To be used around each piece of work that computes levels in contexts of
    its own: the expressions of a module are used until the end, and would keep
    the contexts of all pieces. *)
val releasing_contexts : (unit -> 'a) -> 'a


(** {2 Annotations}

    The functions raise [Not_found] if there is no annotation. *)

module StringSet : Set.S with type elt = string

(** The level, for each argument whether the level of an application depends
    on the level of the argument, and the names of the parameters on which the
    level depends. *)
type level_info = LevelInfo of int * bool list * StringSet.t

val has_level : 'a wrapped -> bool
val rm_level : 'a wrapped -> 'a wrapped
val get_level : 'a wrapped -> int
val get_level_weights : 'a wrapped -> bool list

(** The level of a declared operator of the given kind, which must not be
    `Unknown`. *)
val kind_to_level : kind -> int


(** The visitor of {!rm_expr_level}. *)
class virtual ['s] _rm_expr_level : ['s] E_visit.map_visible_hyp
