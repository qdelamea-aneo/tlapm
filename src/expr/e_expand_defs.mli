(** Expansion of the definitions that the operators `ENABLED` and `\cdot` have
    to see, before these operators are replaced.

    `ENABLED A` binds the occurrences of variables under a prime in `A`, also
    those in the bodies of the definitions that `A` uses. So a definition has
    to be expanded if it can contain an occurrence that is bound, which is
    decided by its level: 2 or more in the scope of `ENABLED`, 1 or more under
    a prime in that scope. The same holds for the first argument of `\cdot`;
    for the second one, the operator binds the occurrences that are not under
    a prime. *)
open E_t


(** [expand cx e] is [e] with these definitions expanded, for the occurrences
    of `ENABLED` ([~expand_enabled]) and of `\cdot` ([~expand_cdot]), of
    which one at least has to be given. [e] has level information.

    [~instantiation:true] means that [e] belongs to a module that is being
    instantiated: the substitution of `INSTANCE` will be applied to the
    result. Otherwise [e] is a proof obligation. In both cases, the wrappers
    in the result (`Expr.Wrapper`) are such that each part of their bodies is
    evaluated where it is written: they are settled in the first case and
    clean in the second (`Expr.Wrapper_normal`).

    @raise Failure with a message for the user if a definition has to be
      expanded and [~autouse] is [false], if a declared operator would have
      to be expanded, or if `ENABLED` occurs in the scope of `\cdot` or
      conversely and is not to be expanded *)
val expand :
    ?instantiation:bool ->
    ctx -> expr ->
    expand_enabled:bool ->
    expand_cdot:bool ->
    autouse:bool ->
        expr
