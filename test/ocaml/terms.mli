(** Evaluation of the terms of the verified checker, as the comments of
    verified/temporal_quantifiers/checker/Syntax.thy explain them, in the
    models of {!Semantics}. This reading of the terms does not use the
    translation: to know the constant operators from their names, it compares
    the names with those of a list of operators. *)
open Tlapm_lib
open Expr.Ee_checker.Ee_checker

exception Wrong of string

type model = {
    interpretation : Semantics.interpretation ;
    context : (string * Semantics.meaning) array ;
        (** the name and the meaning of the hypothesis at each position *)
}

(** [value m ~variables ~rigids ~bound e w]. [variables]: for each index, the
    component of the state; [rigids]: the values, innermost first; [bound]:
    the number of variables that are not declared in the context.
    @raise Wrong if the term is not well-formed for the model *)
val value :
    model -> variables:int list -> rigids:Semantics.value list ->
    bound:int -> tm -> Semantics.world -> Semantics.value

val holds :
    model -> variables:int list -> tm -> Semantics.world -> bool

(** Whether the hypothesis holds: an assumption, or a fact for all values of
    the variables that it declares. *)
val hypothesis_holds :
    model -> variables:int list -> hyp -> Semantics.world -> bool

(** All pairs of different operators, in the list, with the same name. *)
val same_names : unit -> (string * string) list

(** A short text, for reports. *)
val show : tm -> string

val int : nat -> int
