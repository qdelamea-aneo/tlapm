(* Compute expression levels. *)
open Property

open E_t
open E_visit


module StringSet: Set.S with type elt = string


type level_info = LevelInfo of int * bool list * StringSet.t


val exprlevel: level_info pfuncs
val has_level: 'a Property.wrapped -> bool
val rm_level: 'a Property.wrapped -> 'a Property.wrapped
val get_level_info: 'a Property.wrapped -> level_info
val get_level: 'a Property.wrapped -> int
val get_level_weights: 'a Property.wrapped -> bool list
val get_level_args: 'a Property.wrapped -> StringSet.t
val assert_has_correct_level: expr -> unit
val kind_to_level: kind -> int


class virtual ['s] _rm_expr_level : ['s] E_visit.map_visible_hyp

val compute_level: ctx -> expr -> expr
(** [compute_hyp_level cx h] is one step of [compute_level] over the
    context of a sequent: it returns the visitor context after [h] (note:
    it holds [h] without its own level annotation) and [h] annotated with
    levels.  Folding it over a context from [cx] and then calling
    [compute_level] on the active part in the final context gives the
    context and active part of [compute_level cx (Sequent sq)]. *)
val compute_hyp_level: ctx -> hyp -> ctx * hyp
type level_memo
val new_level_memo: unit -> level_memo
(** Same result as [compute_level cx e]; remembers the levels of the
    hypotheses of [cx] that [e] refers to, for later calls on contexts that
    share a physical (==) prefix with [cx]. *)
val compute_level_memo: level_memo -> ctx -> expr -> expr
val rm_expr_level: ctx -> expr -> expr

val newcache: expr -> expr
