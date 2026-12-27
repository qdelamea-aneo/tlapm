(* Dereferencing subexpression references.

Copyright (C) 2011  INRIA and Microsoft Corporation
*)
open E_t


val resolve_bang:
    hyp Deque.dq -> expr ->
    expr list -> sel list -> expr
(* Whether the expression mentions one of the last hypotheses of its context,
of which the number is given. *)
val mentions_last: int -> expr -> bool
val is_badexp: expr -> bool
val badexp: expr

(** On the arguments that an operator of an instance `I(x) == INSTANCE M` gets
    in the instantiated definitions, before those that are written in `M`:
    they have no number. *)
val instance_argument: unit Property.pfuncs
