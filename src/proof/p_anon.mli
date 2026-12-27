(*
 * proof/anon.mli --- anonymise proofs
 *
 *
 * Copyright (C) 2008-2010  INRIA and Microsoft Corporation
 *)

(** Anonymize proofs *)

class anon : object
  inherit [string list] P_visit.map
  method find_name : Expr.T.ctx -> string -> (int * Expr.T.hyp) option
    (** see `Expr.Anon.anon` *)
  method declared_name : Expr.T.ctx -> Expr.T.hyp -> Util.hint -> Util.hint
    (** see `Expr.Anon.anon` *)
end
val anon : anon
