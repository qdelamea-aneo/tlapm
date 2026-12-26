(** Provenance of the hypotheses of a proof obligation: what has been
    ASSUMED, and what has been PROVED from the hypotheses before it.

    A check that depends on what may differ between two behaviors, or
    between two steps from the same state, must look at the assumptions, and
    at all of them: also at those that are hidden, because a proved fact can
    depend on them, and also at the domain of a declaration, because
    `NEW c \in S` assumes `c \in S`. Use {!assumptions}, which omits none. *)
open Property
open E_t


(** Property of the `Fact` hypotheses that stand for something PROVED from
    the hypotheses before them: a theorem, a proved step, a fact cited in
    `BY` or `USE` (for which there is a proof obligation).

    Invariant: a behavior that satisfies all assumptions (see
    {!assumptions}) that precede such a fact satisfies the fact too, if the
    other obligations of the proof are valid.

    The property may only be assigned where such a hypothesis is created
    (`Module.T.hyps_of_modunit`, `Module.Gen.generate`, `Proof.Gen`).
    Losing it is harmless: the fact then counts as an assumption. *)
val derived : unit pfuncs

(** [mark_derived h] is [h] with the property {!derived} if [h] is a `Fact`,
    and [h] otherwise. *)
val mark_derived : hyp -> hyp

val is_derived : hyp -> bool

(** The evidence that a hypothesis has the property {!derived}. Only this
    module makes values of this type, so a type that contains one can say
    that something is done with a proved fact, and never with an
    assumption. *)
type proved

val proved : hyp -> proved option


type assumption = {
  cx : ctx ;  (** the context of [formula]: a prefix of the hypotheses *)
  formula : expr ;
  origin : hyp ;  (** the hypothesis that makes the assumption *)
}

(** All assumptions of the hypotheses, usable or hidden, in order: the
    `Fact`s without the property {!derived}, and `c \in S` for each
    declaration `NEW c \in S`.
    Raises [Failure] for the declaration of a tuple, whose assumption is not
    representable as a formula in the context. *)
val assumptions : hyp Deque.dq -> assumption list
