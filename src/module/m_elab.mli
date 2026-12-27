(** Elaboration of modules.

    Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open M_t


(** [normalize mcx cx m]: the module [m], as it was parsed, in the context
    [cx] of the enclosing modules. [mcx] contains the elaborated modules that
    [m] depends on; the result contains [m] too.

    Names are replaced by indices, `EXTENDS` by the elaborated units of the
    extended modules, instances by the definitions, axioms and theorems of
    the instantiated module after the substitution, and the structured proofs
    by simpler ones, from which the obligations are generated.  A name is
    looked up once, in the module where it is written; see `M_scope`.

    The substitution of an instance is refused if it could make a theorem of
    the instantiated module false: a constant of a module that is not a
    constant module can be replaced only by a constant, a variable only by a
    state function, and an operator only by a Leibniz operator. `ENABLED` and
    `\cdot` are rewritten before the substitution (`Expr.Wrapper`), and a
    module that contains `-+->` cannot be instantiated.
    @raise Failure after a message *)
val normalize :
    modctx -> Expr.T.ctx -> mule ->
        modctx * mule * summary
