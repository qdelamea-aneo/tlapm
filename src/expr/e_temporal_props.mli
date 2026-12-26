(** The time of facts: whether a fact holds now, or always.

    Copyright (C) 2013  INRIA and Microsoft Corporation
*)
open E_t


(** [compute_time cx e] is `Always` if [e] holds at all later points of a
    behavior whenever it holds (it is closed under suffixes), by the form of
    [e], and `Now` otherwise. *)
val compute_time : ctx -> expr -> time

(** [check_time_change hyps time]: the time of the scope that the hypotheses
    open in a scope of the given time. A theorem holds always, but not under an
    assumption that holds now. *)
val check_time_change : ctx -> time -> time

(** Forget the time of every fact in an expression, at any depth of nested
    sequents. This is necessary after a substitution, which can replace a
    constant by a state function. *)
val unset_time : expr -> expr
