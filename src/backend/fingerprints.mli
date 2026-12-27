(* Computing fingerprints of proof obligations.

Copyright (C) 2011  INRIA and Microsoft Corporation
*)

val fingerprint: Proof.T.obligation -> string
(** Returns a fingerprint for an obligation: two obligations with the same
    fingerprint are both valid, or none is.

    It depends on the pragmas, on the usable assumptions, and on all
    declarations and definitions that the obligation uses, directly or not,
    also on the bodies of those definitions that are hidden. So a result is
    not reused after a change of such a definition. The hidden assumptions of
    the context do not matter, and must not be given to a back-end. *)

val write_fingerprint: Proof.T.obligation -> Proof.T.obligation
(** The obligation with its fingerprint. *)
