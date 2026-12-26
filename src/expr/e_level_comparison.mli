(** The pragma `LevelComparison`.

    It proves the goal of an obligation of the form

      ASSUME declarations1,
             ASSUME declarations2 PROVE expr,
             declarations3
      PROVE  goal

    if `goal` results from `expr` by renaming the identifiers of
    `declarations2`, such that the levels of the identifiers do not increase:
    the nested sequent is a metatheorem that holds for all declarations of the
    kinds that it declares.

    Free identifiers are identified by the position of their declaration,
    because different declarations in scope can have the same name (after
    instantiation of a module, or by shadowing).

    - An identifier declared in `declarations1` denotes the same operator in
      `expr` and in `goal`, so it corresponds only to itself.
    - An identifier declared in `declarations2` can be renamed: this is an
      instantiation of a universal (metatheoretic) quantifier, outside of its
      scope. The new identifier is declared anywhere in the context of the
      goal.

    An identifier declared with `VARIABLE` is independent of the declarations
    before it, for example in `ENABLED`. So it can be renamed only to a
    variable that is declared after the identifiers that replace those (for
    identifiers in `declarations1`, after these identifiers themselves). In
    particular, two variables cannot be renamed to the same one. *)
open E_t


(** Replaces the goal of the sequent by `TRUE` if the pragma applies.
    @raise Failure otherwise *)
val check_level_change : ctx -> expr -> expr
