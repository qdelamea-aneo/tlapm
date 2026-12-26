(*
 * expr/e_action.mli --- expand action operators using quantification
 *
 *
 *)
open E_t


val enabled_axioms: ctx -> expr -> expr
val enabled_rewrites: ctx -> expr -> expr

(** Whether the goal of the sequent holds of the current state and every next
    state, if the obligations of the proof are valid: no assumption of the
    context, usable or hidden, is about more than the current state. This is
    the condition for applying {!enabled_rules} to the obligation. *)
val holds_for_every_next_state: sequent -> bool

(** Property of an obligation: the value of {!holds_for_every_next_state}
    for the obligation as generated. Its absence means refusal. *)
val enabledrules_allowed: bool Property.pfuncs

(** Replaces the goal `ENABLED A => ENABLED B` of a sequent by `A => B`, and
    `ENABLED A <=> ENABLED B` by `A <=> B`. The caller must have checked
    {!enabledrules_allowed}. *)
val enabled_rules: ctx -> expr -> expr
val normalize_wrappers: ctx -> expr -> expr
val lambdify:
    ?instantiation:bool ->
    ctx -> expr ->
    lambdify_enabled:bool ->
    lambdify_cdot:bool ->
    autouse:bool ->
    used_identifiers:string list ->
        expr
val quantify:
    ctx -> expr ->
    expand_enabled:bool ->
    expand_cdot:bool ->
        expr
val expand_action_operators:
    ctx -> expr ->
    expand_enabled:bool ->
    expand_cdot:bool ->
    autouse:bool ->
    used_identifiers: string list ->
        expr
