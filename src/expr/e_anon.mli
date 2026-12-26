(** Replacement of the names of declared and defined operators by indices.

    Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open E_t


(** Whether a hypothesis declares or defines the given name. *)
val hyp_is_named : string -> hyp -> bool

(** The visitor replaces `Opaque` names by the indices of the last
    declarations with these names in the context, resolves subexpression
    references, removes `@`, and computes the times of the facts that have
    none. The state is the list of the names of the steps that do not
    introduce an assumption.
    @raise Failure if a name is not declared *)
class anon : object
  inherit [string list] E_visit.map

  (** What a name means in a context: the last declaration or definition with
      this name, with its number counted from 0 at the end of the context.
      `Module.Elab` replaces this method, because the context of a module can
      contain names of other modules that are not visible. *)
  method find_name : ctx -> string -> (int * hyp) option
end

val anon : anon
