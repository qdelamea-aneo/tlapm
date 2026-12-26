(** Evaluation of TLA+ expressions in finite models, directly from their
    definitions: an independent reading of the syntax trees, to compare with
    what the proof manager makes of them.

    A model gives values from a small universe to the constants, and a
    behavior that ends in a loop. *)
open Tlapm_lib

type value =
    | Bool of bool
    | Num of int
    | Str of string
    | Set of value list  (** sorted *)
    | Function of (value * value) list
        (** the values of the arguments, sorted; tuples and records are
            functions *)

val set : value list -> value
val func : (value * value) list -> value
val tuple : value list -> value
val record : (string * value) list -> value

val show_value : value -> string

(** The values of variables, bound identifiers and unknown functions. *)
val universe : value list

(** All lists of the given length of elements of the list. *)
val tuples : int -> 'a list -> 'a list list

(** A state: the values of the variables in scope, in the order of their
    declarations. *)
type state = value list

(** A point of a behavior. *)
type world

(** [world states loop i]: the behavior whose state number [k] is
    [states.(k)], and that continues with the state number [loop] after the
    last one; at the point [i]. *)
val world : state array -> int -> int -> world

(** The points after this one, this one included. *)
val suffixes : world -> world list
val current : world -> state
val next : world -> world

val states : world -> state array

(** The same behavior, with a loop of at least two states. *)
val unroll : world -> world

(** The behavior with other states, computed from its points. *)
val map_states : (world -> state) -> world -> world
val index : world -> int

(** The meaning of an identifier: a function of the meanings of its arguments
    (which are functions of the point where they are evaluated) and of the
    point. *)
type meaning = Meaning of (meaning list -> world -> value)

val constant : value -> meaning
val variable : int -> meaning

(** The expression is not supported, or not well-formed. *)
exception Unsupported of string

type interpretation = {
    unspecified : (string -> value list -> value) option ;
        (** the values that the model chooses for what TLA+ or this module
            does not specify: `0[1]`, `TRUE + 0`, `S \X T`, ... An expression
            with such a value is unsupported if there is no function *)
    variants : world -> world list ;
        (** the behaviors that `\EE x` quantifies over: they have the value of
            `x` at the end of each state *)
    hidden : bool ;
        (** whether a hidden assumption of a sequent within the formula is
            supported: it is an assumption like the others *)
    choose : value list -> value ;
        (** the choice function of `CHOOSE`; its argument is sorted *)
    symbol : string -> meaning ;  (** the meaning of `Opaque` identifiers *)
    propositional : bool ;
        (** Whether a sequent within the formula is read as the implication
            from its facts to its conclusion, as the PTL back-end does.
            Otherwise it is true for all values of what it declares. *)
    rigid_variables : bool ;
        (** Whether `NEW VARIABLE x` in a sequent within the formula declares
            two constants, for `x` and for the symbol of `x'`, as the
            first-order back-ends read it. *)
}

(** The interpretation that supports nothing of the above *)
val interpretation : interpretation

(** The value of a constant operator. *)
val operator :
    interpretation -> Builtin.builtin -> value list -> value
val unspecified : interpretation -> string -> value list -> value
val elements : interpretation -> value -> value list
val member : interpretation -> value -> value -> bool
val apply : interpretation -> value -> value -> value
val update : interpretation -> value -> value list -> value -> value

(** The behaviors that differ from this one by the values of a new variable
    (by default, in the universe), which come at the end of the states. *)
val extensions : ?values:value list -> world -> world list

(** The behaviors obtained by repeating some states once. *)
val stuttering : world -> world list

(** The values of the identifiers of a context, innermost first. *)
type environment = meaning list

(** The meaning of an expression that can be an operator. *)
val meaning : interpretation -> environment -> Expr.T.expr -> meaning

(** [define i env df]: the meaning of the operator that is defined. *)
val define : interpretation -> environment -> Expr.T.defn -> meaning

val eval :
    interpretation -> environment -> Expr.T.expr -> world -> value

val holds :
    interpretation -> environment -> Expr.T.expr -> world -> bool

(** Whether an obligation is true at a point, for the given meanings of its
    declarations: a visible fact is assumed there, or at all later points if
    its time is `Always`. The definitions get their meanings from their
    bodies. *)
val obligation_holds :
    interpretation -> meaning list -> Expr.T.sequent -> world -> bool

(** The value of the goal of the obligation, or `TRUE` if an assumption is
    false. *)
val obligation_value :
    interpretation -> meaning list -> Expr.T.sequent -> world -> value
