(** Search for the witnesses that `Ee_checker.check` asks for.

    NOT TRUSTED. This module proposes certificates (values of the type
    `rule`), which the caller must give to `check`. An error here can only
    make a correct step fail, or a message unclear. *)
open Ee_checker.Ee_checker

type request = EEIntro | EEElim | AAIntro | AAElim | Trace | Insert

(** Too many ways to match the quantified formula with the facts. *)
exception Gave_up

val max_attempts : int

(** A certificate that `check` accepts, if one is found.
    Witnesses are found by matching the conjuncts of the quantified formula
    with the available facts.
    @raise Gave_up *)
val find : request -> obligation -> rule option

(** [search k pats facts try_]: [try_ sub] for each way [sub] to match every
    pattern that mentions one of the [k] innermost variables with one of the
    facts, until it returns a result. [sub.(i)] is the value of the variable
    [i], if it occurs.
    @raise Gave_up *)
val search :
  int -> tm list -> tm list -> (tm option array -> 'a option) -> 'a option

(** The witnesses, in the order of the quantifiers. *)
val to_list : tm option array -> tm list

(** [closest hyps ants g]: for a formula [g] = `\EE xs : F`, the witnesses for
    which the fewest conjuncts of the instance of `F` are missing among the
    available facts, and these conjuncts. *)
val closest : hyp list -> tm list -> tm -> (tm list * tm list) option

(** [lower d r e]: the term [e], found under [d] variable binders and [r]
    rigid binders, moved out of their scope.
    @raise No if it mentions their identifiers *)
val lower : int -> int -> tm -> tm

exception No

(** Does the term mention one of the [k] innermost variables? *)
val mentions : int -> tm -> bool

val int : nat -> int
