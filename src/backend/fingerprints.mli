(* Computing fingerprints of proof obligations.

Copyright (C) 2011  INRIA and Microsoft Corporation
*)

val fingerprint:
    normalize:(Proof.T.obligation -> Proof.T.obligation) ->
    Proof.T.obligation -> string
(** Returns a fingerprint for an obligation: two obligations with the same
    fingerprint are proved by the same proofs. The levels of the expressions
    are computed where they are missing.

    [normalize] is what is done with the obligation before the rewriting that
    its pragmas ask for and before the front-ends. It expands the usable
    definitions and the `LET`s, keeps the other hypotheses and their order,
    and does with a definition what depends only on the definitions
    that it refers to. The result depends on the level (and on similar properties)
    that a hidden definition has after [normalize]. *)

val write_fingerprint:
    normalize:(Proof.T.obligation -> Proof.T.obligation) ->
    Proof.T.obligation -> Proof.T.obligation
(** The obligation with its fingerprint. *)

val fingerprint_ignoring_levels: Proof.T.obligation -> string
(** A hash of an obligation that is computed fast enough for the LSP server.
    It must not be used to look up the proof state in the actual
    proof-checking: it ignores what [normalize] and the levels above
    are needed for. *)
