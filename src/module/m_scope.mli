(** What the names of a module mean.

    A module is elaborated once, in its own scope (`M_elab.normalize`).  The
    result contains no name that is looked up later: identifiers are indices
    of the context, and instances are expanded.  `EXTENDS` and `INSTANCE` copy
    these elaborated units, so a name of a copy cannot get another meaning in
    the module that receives it.  This file contains what such copies need:

    - the identity of a unit, by which `EXTENDS` recognizes a unit that the
      context contains already.  The unit is then not copied, and the indices
      of the units after it are redirected to the one that is there.  This
      happens when two extended modules extend a third one, and when a
      submodule extends a module that an enclosing module extends too.

    - the scope: a persistent map from names to meanings.  A submodule starts
      with the scope of the enclosing module at the place where it is written
      (`inherit_all`), so it never sees what the enclosing module defines later,
      whatever the positions in the context are.

    A module exports the names of the units of its elaborated body that are
    not local, each with the meaning that this unit has, and a submodule also
    the names `outer_prop`.  `M_elab` keeps this true: a unit whose name means
    something else in the module (SANY keeps the first meaning) becomes local
    and gets another name.

    Two units with different identities are one if they are the same
    declaration of a name in two modules that are extended, or definitions
    with the same text and the same name; this is decided when the second
    one is added, and the context then has one hypothesis for both. *)

(** The identity of a unit of an elaborated module: the module where the unit
    was written or made by an `INSTANCE`, and a number.  The module is [M] for
    the module of a file and [M!N] for its submodule [N].  Copies made by
    `EXTENDS` keep the identity, units made by `INSTANCE` get a new one. *)
type id = string * int

val unit_prop : id Property.pfuncs

module Units : Map.S with type key = id

(** [submodule_id id name]: the submodule [name] of the module [id]. *)
val submodule_id : string -> string -> string

(** Property of the assumptions and theorems whose names are not exported:
    those of a `LOCAL INSTANCE`.  (A definition says itself that it is
    local.) *)
val local_prop : unit Property.pfuncs

(** The name of a local unit is not visible in other modules; `INSTANCE` and
    the elaboration make it unique with a suffix.  The name without it. *)
val unsalted : string -> string

(** Where a name of a module refers to: the position in the context, counted
    from its beginning, and what is there. *)
type kind = Declaration | Definition | Fact_name
type meaning = { position : int; kind : kind }

(** Property of an elaborated submodule: the names that it exports and that
    are not units of its body but hypotheses of its context, because it
    extends a module whose units the context contains already. *)
val outer_prop : (string * meaning) list Property.pfuncs

(** The meanings of the names that are visible at a place of a module. *)
type 'a t

type 'a binding = {
  meaning : 'a;
  others : 'a list;
    (** not empty if the name is ambiguous: modules that are extended give it
        several meanings *)
  exported : bool;
  inherited : bool;
    (** from an enclosing module: visible, but not a name of this module *)
}

val empty : 'a t

(** The scope at the beginning of a submodule that is written at the place of
    the given scope. *)
val inherit_all : 'a t -> 'a t

val find : 'a t -> string -> 'a binding option

(** [add scope ~exported name x]: the module itself gives [name] the meaning
    [x], whatever it meant before. *)
val add : 'a t -> exported:bool -> string -> 'a -> 'a t

(** [extend ~same scope name x]: a module that is extended exports [name] with
    the meaning [x].  It replaces an inherited meaning, as for SANY.  If the
    name has another meaning from a module that is extended, then the name
    becomes ambiguous. *)
val extend : same:('a -> 'a -> bool) -> 'a t -> string -> 'a -> 'a t

(** The names that the module exports, with all their meanings. *)
val exported : 'a t -> (string * 'a) list
