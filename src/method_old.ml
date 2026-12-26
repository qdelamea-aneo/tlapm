(*
 * method_old.ml --- abstraction of methods : old version to keep fingerprints compatibility
 *
 *
 * Copyright (C) 2008-2010  INRIA and Microsoft Corporation
 *)


type t =
  | Isabelle of string
  | Zenon of zenon
  | Smt | Yices | Z3 | Cooper
  | Sorry (*| Fail*)


and zenon = { zenon_timeout : float ;
              zenon_fallback : t}


type status_type = Trivial | BeingProved | Success of t | Fail of t | Checked | Interrupted of t


open Format

let pp_print_tactic_fp ff = function
  | Isabelle is ->
      fprintf ff "isabelle=%s" is
  | Zenon zen ->
      fprintf ff "zenon=%g" zen.zenon_timeout
  | Smt ->
      fprintf ff "smt= "
  | Yices ->
      fprintf ff "yices= "
  | Z3 ->
      fprintf ff "z3= "
  | Cooper ->
      fprintf ff "cooper= "
  | Sorry ->
      fprintf ff "sorry= "
(*  | Fail ->
      fprintf ff "fail= "*)
