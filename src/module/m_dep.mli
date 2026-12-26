(*
 * Copyright (C) 2011  INRIA and Microsoft Corporation
 *)
open Util.Coll

open M_t


(** The names of modules in a module that are not its submodules, and the
    names of its submodules. *)
val external_deps: mule_ Property.wrapped -> Hs.t * Hs.t

(** The modules in the order of their dependencies, flattened. *)
val schedule: modctx -> modctx * mule list
