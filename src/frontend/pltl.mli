(** Translation of an obligation to propositional linear temporal logic.

    `WF`, `SF`, `~>`, `[A]_v` and `<<A>>_v` are replaced by their definitions,
    a fact that holds always gets a `[]`, and every subformula that does not
    begin with a propositional or temporal operator or a prime is replaced by a
    propositional variable (`Coalesce.coalesce`). The result, in which a
    sequent is read as the implication from its facts to its goal, is valid
    only if the obligation is.

    Copyright (C) 2013  INRIA and Microsoft Corporation
*)

val process_obligation : Proof.T.obligation -> Proof.T.obligation
