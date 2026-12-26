(** Rewriting of the operators `ENABLED` and `\cdot`.

    The occurrences of variables that these operators bind are replaced by
    constants. For a proof obligation, the constants are then bound by `\E`:

      ENABLED (x' = y)        becomes   \E x_1 :  x_1 = y

    For a module that is being instantiated, they are bound by a `LAMBDA`
    (see `Expr.Wrapper`), before the substitution of `INSTANCE` is applied. *)
open E_t


(** [lambdify cx e]: `ENABLED` ([~lambdify_enabled]) and `\cdot`
    ([~lambdify_cdot]) are replaced by wrappers. `WF` and `SF` are expanded
    first. The definitions that contain bound occurrences are expanded, see
    `Expr.Expand_defs` for [~instantiation], [~autouse] and the exceptions.
    The parameters of the wrappers get names that are not in
    [~used_identifiers]. *)
val lambdify :
    ?instantiation:bool ->
    ctx -> expr ->
    lambdify_enabled:bool ->
    lambdify_cdot:bool ->
    autouse:bool ->
    used_identifiers:string list ->
        expr

(** [expand_action_operators cx e], for a proof obligation [e]: `ENABLED`
    ([~expand_enabled]) and `\cdot` ([~expand_cdot]) are replaced by `\E`. One of
    them at least has to be given. The other arguments and the exceptions are
    those of {!lambdify}. *)
val expand_action_operators :
    ctx -> expr ->
    expand_enabled:bool ->
    expand_cdot:bool ->
    autouse:bool ->
    used_identifiers:string list ->
        expr

(** Writes `UNCHANGED e`, `[A]_v` or `<<A>>_v` with primes and propositional
    logic. *)
val expand_propositional_action_operators : expr -> expr
