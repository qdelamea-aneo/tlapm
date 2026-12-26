(** Expansion of operators of TLA+ to their definitions.

    Each function replaces all occurrences in an expression, by an expression
    with the same value. The hidden definitions and facts of a sequent are not
    changed: a prover does not see their bodies, and the properties that tlapm
    reads of them have to stay those of the fingerprint
    (`Backend.Fingerprints`).

    Copyright (C) 2013  INRIA and Microsoft Corporation
*)
open E_t


(** [rewrite_unch e] is `UNCHANGED e`, written with primes. *)
val rewrite_unch : expr -> expr

(** `UNCHANGED e` *)
val expand_unchanged : unit E_visit.scx -> expr -> expr

(** `[A]_v`, `<<A>>_v`, `[][A]_v` and `<><<A>>_v` *)
val expand_action : unit E_visit.scx -> expr -> expr

(** `F ~> G` *)
val expand_leadsto : unit E_visit.scx -> expr -> expr

(** `WF_v(A)` and `SF_v(A)` *)
val expand_fairness : unit E_visit.scx -> expr -> expr

(** Whether an expression is what `expand_fairness` makes of `WF_v(A)` or
    `SF_v(A)`, possibly after a substitution. If it is, then `v` and `A`, unless
    it has been changed so that they can not be found. *)
val expanded_fairness : expr -> (expr * expr) option option
