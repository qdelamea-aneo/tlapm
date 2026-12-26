(** The rules about `ENABLED`: the pragmas `ENABLEDaxioms`,
    `ENABLEDrewrites` and `ENABLEDrules`.

    Each function maps the sequent of an obligation to a sequent that implies
    it (for {!rules}: under a condition). *)
open E_t


(** Replaces the goal by `TRUE` if it is an instance of an axiom about
    `ENABLED`, for example `ENABLED (A \/ B) <=> (ENABLED A \/ ENABLED B)`.
    Otherwise the sequent is not changed. *)
val axioms : ctx -> expr -> expr

(** Moves `ENABLED` inwards in the whole sequent, as long as possible. Each
    step replaces `ENABLED A` by an expression with the same value. *)
val rewrites : ctx -> expr -> expr

(** Whether the goal of the sequent holds of the current state and every next
    state, if the obligations of the proof are valid: no assumption of the
    context, usable or hidden, is about more than the current state. This is
    the condition for applying {!rules} to the obligation. *)
val holds_for_every_next_state : sequent -> bool

(** Property of an obligation: the value of {!holds_for_every_next_state}
    for the obligation as generated. Its absence means refusal. *)
val allowed : bool Property.pfuncs

(** Replaces the goal `ENABLED A => ENABLED B` of a sequent by `A => B`, and
    `ENABLED A <=> ENABLED B` by `A <=> B`. The caller must have checked
    {!allowed}. *)
val rules : ctx -> expr -> expr
