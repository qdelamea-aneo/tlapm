(** The symbol for a primed identifier.

    The front-end for first-order provers replaces `x'`, for a declared `x`,
    by an identifier of its own. The back-ends must bind this identifier
    wherever they bind a variable `x`, otherwise it is free in a scope in
    which it depends on `x`. So they have to agree on its name. *)

(** [symbol x] is the name that stands for `x'`. It is not a TLA+
    identifier. *)
val symbol : string -> string

(** [base s] is [Some x] if [s = symbol x]. *)
val base : string -> string option
