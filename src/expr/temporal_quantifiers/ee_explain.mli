(** Why a rule for the temporal quantifiers does not apply, for the user.

    Not trusted: the text has no influence on the verdict. The conditions are
    the ones of the verified checker, evaluated with the functions that it
    exports. *)

(** The reasons why the search has found no certificate that `check` accepts.
    [gave_up]: the search was too long. *)
val refusal :
  Ee_search.request -> gave_up:bool -> Ee_translate.t -> string

(** How a rule applies: the witnesses. *)
val acceptance : Ee_translate.t -> Ee_checker.Ee_checker.rule -> string

(** Why a formula is not recognised as invariant under stuttering, or as well
    formed. [None] if it is. *)
val not_si : Ee_print.t -> Ee_checker.Ee_checker.tm -> string option
val not_wf : Ee_print.t -> Ee_checker.Ee_checker.tm -> string option
