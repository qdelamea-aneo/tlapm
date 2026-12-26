(** Translation of an obligation to first-order logic.

    `UNCHANGED e`, `[A]_v` and `<<A>>_v` are replaced by their definitions. The
    primes and the operators `[]` and `<>` are moved inwards as far as this is
    an equivalence. What remains under them is replaced by symbols
    (`Coalesce.coalesce_modal`); the symbol of `x'` is `Primed.symbol`. The
    result is valid only if the obligation is.

    Copyright (C) 2013  INRIA and Microsoft Corporation
*)

val process_obligation : Proof.T.obligation -> Proof.T.obligation
