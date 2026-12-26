(** Terms of the verified checker, printed in TLA+ for messages.

    Not trusted. All definitions are expanded in a term, and it has no names
    for bound identifiers: they are found again by comparing the bodies of
    the binders with those of the obligation. *)
open E_t

type t

val make : Ee_translate.t -> t

(** [term pr ~xs t]: the term [t], in the scope of the context of the
    obligation and of the new variables [xs] (the last one is innermost).
    A very long text is cut. *)
val term : t -> ?xs:Util.hint list -> Ee_checker.Ee_checker.tm -> string

(** The name of the hypothesis at a position of the context. *)
val name : t -> int -> string

(** The names of the variables that `\EE` binds in a formula, one for each
    witness of a list. *)
val bound : t -> int -> Ee_checker.Ee_checker.tm -> Util.hint list

(** [hypothesis pr p]: the formula of the fact, or the domain of the
    declaration, at the position [p], as it is written. *)
val hypothesis : t -> int -> string

(** The formula of a fact is an ASSUME / PROVE, or a name of one. *)
val is_sequent : t -> int -> bool

val hint : string -> Util.hint

(** Print an expression in a context; very long texts are cut. *)
val expr : ctx -> expr -> string
