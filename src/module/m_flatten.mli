(** Flatten modules (i.e., remove `EXTENDS` statements).

    Copyright (C) 2011  INRIA and Microsoft Corporation
*)
open M_t


(** The modules that are files, by name, as they were parsed. *)
type modules

val modules : modctx -> modules

(** The module with the units of the modules that it extends, each of them
    once, before its own units.  The same is done in its submodules, which do
    not repeat a module that an enclosing module extends.  Each unit has the
    property `M_scope.origin_prop`.
    @raise Failure after a message, if a module extends itself or if the name
    of an extended module is unknown or ambiguous *)
val flatten : modules -> mule -> mule
