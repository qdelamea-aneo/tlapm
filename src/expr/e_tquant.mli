(* Checked proof rules for the temporal quantifiers `\EE` and `\AA`.

See the comments in the implementation and the documentation of the
pragmas `EEIntro`, `EEElim`, `AAIntro`, `AAElim`, `EEHistory`, `EEClock`,
`EEProphecy` in the module `TLAPS`.
*)
open Property
open E_t


(** {2 Provenance of facts} *)

(** Property of the `Fact` hypotheses that stand for something PROVED from
    the hypotheses before them (theorems, proved steps, facts cited in `BY`
    or `USE`), as opposed to assumptions.  It must only be assigned where
    such a hypothesis is created. *)
val derived : unit pfuncs

(** [mark_derived h] is [h] with the property [derived] if [h] is a `Fact`,
    and [h] otherwise. *)
val mark_derived : hyp -> hyp

val is_derived : hyp -> bool


(** {2 The rules} *)

type verdict =
  | Accepted of string  (** how the rule applies *)
  | Refused of string  (** the condition that failed, for the user *)

(** [check rule sq] decides whether [rule] proves the obligation [sq]
    (the context includes hidden hypotheses and definitions).  It does not
    change the obligation and never raises. *)
val check : Method.tquant_rule -> sequent -> verdict

(** Prints the hypotheses of an obligation with their provenance and the
    verdicts of the predicates SI (invariant under stuttering) and WF (the
    bodies of all temporal quantifiers are SI).  Proved hidden facts are
    only counted unless [all]. *)
val dump : ?all:bool -> Format.formatter -> sequent -> unit


(** {2 Predicates, exposed for tests}

    An unfolded expression lives in the context made of the first [n]
    hypotheses of an obligation followed by the local hypotheses [loc]
    (innermost first). *)

exception Refuse of string

type top
type env = {
  top : top ;
  n : int ;
  loc : hyp list ;
}

val make_top : hyp Deque.dq -> top

(** [unfold top n d e]: [e], in the context of the first [n] hypotheses and
    [d] local binders, with all definitions replaced by their bodies. *)
val unfold : top -> int -> int -> expr -> expr

(** Strict level (0 to 3) of an unfolded expression; raises [Refuse]. *)
val slevel : env -> expr -> int

(** Return iff the unfolded formula is recognised as invariant under
    stuttering (resp. well formed); raise [Refuse] otherwise. *)
val si : env -> expr -> unit
val wf : env -> expr -> unit

(** [safepos env i e]: the index [i] occurs in [e] only where it denotes
    the value of the variable in the current state. *)
val safepos : env -> int -> expr -> bool

(** Equality up to bound names and the symmetry of `=` and `#`. *)
val eq : expr -> expr -> bool
