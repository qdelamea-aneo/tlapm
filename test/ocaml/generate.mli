(** Random expressions. *)
open Tlapm_lib

(** Whether {!expr} also generates the constructs that only the rules for `\EE`
    and `\AA` read: these quantifiers, functions, tuples, records, sets,
    strings, lists of bounds, ASSUME/PROVE, `ENABLED` of an instantiated
    module, ... *)
val rich : bool ref

(** What is known about an identifier of the context. *)
type identifier = {
    level : int ;  (** of its application to constants *)
    arity : int ;
    first_order : bool ;  (** whether its first argument is an operator `F(_)` *)
    max_argument : int ;  (** the greatest level of an argument *)
}

(** The identifiers in scope, innermost first; [None] for a fact. *)
type scope = identifier option list

val constant : identifier
val variable : identifier

(** [definition scope e]: the identifier that is defined by [e]. *)
val definition : scope -> Expr.T.expr -> identifier

(** [expr st scope ~level ~depth]: an expression of at most the given level and
    depth. *)
val expr : Random.State.t -> scope -> level:int -> depth:int -> Expr.T.expr

(** An operator with one parameter: a `LAMBDA`. *)
val operator : Random.State.t -> scope -> level:int -> depth:int -> Expr.T.expr

(** A definition with zero, one or two parameters (an operator and an
    expression). *)
val body : Random.State.t -> scope -> level:int -> depth:int -> Expr.T.expr

(** The expression in the syntax of TLA+, for the names of the identifiers in
    scope, innermost first. A name `I()!D` is that of a definition of an
    instance `I(a) == INSTANCE ...`: `D` applied to `e1, e2` is written
    `I(e1)!D(e2)`. *)
val text : string list -> Expr.T.expr -> string

(** The parameters, in parentheses, and the body of a definition. *)
val definition_text : string list -> Expr.T.expr -> string * string
