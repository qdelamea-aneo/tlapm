(* Preparation of proof obligations, and calls to backends.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Proof.T
open Types


(** Ship proof obligations to the backend *)
val make_task:
  out_channel ->
  out_channel ->
  (bool -> obligation -> unit) ->
  obligation ->
    Schedule.task
  (** @raise Exit if the toolbox sent the "stop" command. *)


val expand_defs:
    ?what:(Expr.T.wheredef -> bool) ->
    obligation -> obligation

val normalize: obligation -> obligation
(** Expands the usable definitions and the `LET`s, and puts expressions in the
    form that the front-ends expect. No other hypothesis is removed, added or
    moved. *)

val without_hidden_assumptions: obligation -> obligation
(** Replaces the hidden assumptions of the context by [TRUE], which is what the
    front-ends receive. The fingerprint does not contain these assumptions. *)

val prepare_obligation: obligation -> obligation
