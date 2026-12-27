(* Substitution within expressions.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Property
open E_t


type sub

(** Property of a `LAMBDA` whose body refers to the parameters by their names,
    because `Expr.Anon` has not visited it yet.  An application of it is not
    replaced by the body. *)
val by_name : unit Property.pfuncs

(** On the arguments that an operator of an instance `I(x) == INSTANCE M` gets
    in the instantiated definitions, before those that are written in `M`:
    they have no number. *)
val instance_argument : unit Property.pfuncs

(** Property of an expression that has replaced a call `Op(e1, ..., en)` that
    is written in a module.  The part `!k` of the call is `ek`, and not the
    part `!k` of this expression.  The value is the list of the numbers `k`
    for which the two are the same, as for `Op(x, y) == x + y`. *)
val expanded_call : int list Property.pfuncs

(** [mark_call op args e] is [e] with this property, where [e] is the result
    of applying [op] to [args].  If [op] is not an expression that replaces
    the call, [e] does not change.  If [e] has replaced another call before,
    the numbers are those that are right for both. *)
val mark_call : expr -> expr list -> expr -> expr

(** [restrict_call ks e] is [e] with this property, where [e] is the expansion
    of an expression with the property [ks]. *)
val restrict_call : int list -> expr -> expr

val shift : int -> sub
val scons : expr -> sub -> sub
val ssnoc : sub -> expr -> sub
val compose : sub -> sub -> sub

val bumpn : int -> sub -> sub
val bump : sub -> sub
val app_ix : sub -> int wrapped -> expr
val normalize : ?cx:hyp Deque.dq -> expr -> expr list -> expr_
val app_expr : sub -> expr -> expr
val app_exprs : sub -> expr list -> expr list
val app_sel : sub -> sel -> sel
val app_bdom : sub -> bound_domain -> bound_domain
val app_bound : sub -> bound -> sub * bound
val app_bounds : sub -> bound list -> sub * bound list
val app_defn : sub -> defn -> defn
val app_defns : sub -> defn list -> sub * defn list
val app_instance : sub -> instance -> instance
val app_sequent : sub -> sequent -> sequent
val app_hyps : sub -> hyp Deque.dq -> sub * hyp Deque.dq
val app_hyp : sub -> hyp -> hyp
val app_spine : sub -> expr list -> expr list

val extract : sequent -> int -> (sequent * expr) option

val pp_print_sub : E_fmt.ctx -> Format.formatter -> sub -> unit

class map : object
    method expr     : sub -> expr -> expr
    method exprs    : sub -> expr list -> expr list
    method pform    : sub -> pform -> pform
    method sels     : sub -> sel list -> sel list
    method sel      : sub -> sel -> sel
    method sequent  : sub -> sequent -> sub * sequent
    method defn     : sub -> defn -> sub * defn
    method defns    : sub -> defn list -> sub * defn list
    method bounds   : sub -> bound list -> sub * bound list
    (* TODO: method bound    : sub -> bound -> sub * bound *)
    method bound    : sub -> bound -> bound
    method exspec   : sub -> exspec -> exspec
    method instance : sub -> instance -> instance
    method hyp      : sub -> hyp -> sub * hyp
    method hyps     : sub -> hyp Deque.dq -> sub * hyp Deque.dq
    method normalize : ?cx:hyp Deque.dq -> expr -> expr list -> expr_
end

class map_visible_hyp : map
