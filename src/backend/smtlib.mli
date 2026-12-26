(*
 * backend/smtlib.ml --- direct translation to SMT-LIB
 *
 *
 * Copyright (C) 2022  INRIA and Microsoft Corporation
 *)

(** Replace special characters by strings.  The result contains only letters,
    digits and underscores.  Shared with module Thf *)
val escaped : string -> string

(** Print in SMT-LIB format a sequent reduced to first-order logic
    without TLA+ primitives
*)
val pp_print_obligation : ?solver:string -> Format.formatter -> Proof.T.obligation -> unit;;

