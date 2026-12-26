(** The proof rules for the temporal quantifiers `\EE` and `\AA`.

    A rule is requested with a pragma of the module `TLAPS`: `EEIntro`,
    `EEElim`, `AAIntro`, `AAElim`, `EETrace`, `EEInsert`. No backend prover is
    called: one obligation is accepted, or refused with an explanation. A
    check has these parts:

    - {!Ee_translate}, trusted: the obligation, with all definitions expanded,
      in the syntax of the checker;
    - {!Ee_search}, not trusted: the witnesses;
    - {!Ee_checker}, generated from Isabelle/HOL: decides. The theorem
      `checker_sound` says that the obligations that it accepts are valid;
    - {!Ee_explain}, not trusted: the message of a refusal. *)
open E_t
open Property

type verdict =
  | Accepted of string  (** how the rule applies *)
  | Refused of string  (** the condition that fails, for the user *)

(** [check rule sq] decides whether [rule] proves the obligation [sq]. The
    context must contain all hypotheses, also the hidden ones. Never raises. *)
val check : Method.tquant_rule -> sequent -> verdict

(** The rule and its verdict on an obligation, for the fingerprint of the
    obligation: the verdict depends on hypotheses that are not in the
    fingerprint, because they are not usable. *)
val fingerprint : string pfuncs
val with_fingerprint : Method.tquant_rule -> sequent wrapped -> sequent wrapped

(** Print the hypotheses of an obligation with what is known of them
    (`--debug tquant`). Hidden proved facts are only counted, unless
    [all]. *)
val dump : ?all:bool -> Format.formatter -> sequent -> unit
