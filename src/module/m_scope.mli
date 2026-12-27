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
      Units with the same identity have the same meaning, because a unit is
      never identified with one that means something else: two declarations
      of a name in two modules are two constants or variables, as for SANY.

    - the scope: a persistent map from names to meanings.  A submodule starts
      with the scope of the enclosing module at the place where it is written
      (`inherit_all`), so it never sees what the enclosing module defines later,
      whatever the positions in the context are.

    A module exports the names of the units of its elaborated body that are
    not local, each with the meaning that this unit has.  `M_elab` keeps this
    true: a unit whose name means something else in the module (SANY keeps the
    first meaning) becomes local. *)

(** The identity of a unit of an elaborated module: the module where the unit
    was written or made by an `INSTANCE`, and a number.  The module is [M] for
    the module of a file and [M!N] for its submodule [N].  Copies made by
    `EXTENDS` keep the identity, units made by `INSTANCE` get a new one. *)
type id = string * int

val unit_prop : id Property.pfuncs

module Units : Map.S with type key = id

(** [submodule_id id name]: the submodule [name] of the module [id]. *)
val submodule_id : string -> string -> string

(** Property of the declarations, assumptions and theorems whose names are not
    exported: those of a `LOCAL INSTANCE`, and those whose name means something
    else in the module.  (A definition says itself that it is local.) *)
val local_prop : unit Property.pfuncs

(** The name of a local unit is not visible in other modules; `INSTANCE` and
    the elaboration make it unique with a suffix.  The name without it. *)
val unsalted : string -> string

(** Where a name of a module refers to: the position in the context, counted
    from its beginning, and what is there. *)
type kind = Declaration | Definition | Fact_name
type meaning = { position : int; kind : kind }

(** Property of an elaborated submodule: the submodule as other modules see
    it.  In the submodule itself, the units of the modules that it extends are
    those of its context if an enclosing module extends these modules too.
    The value of this property begins with copies of these units, and the rest
    refers to the copies.  The module is not elaborated again.  `EXTENDS` finds
    the units again by their identity, and for `INSTANCE` they are declarations
    and definitions of the submodule, as for SANY.

    In this form a declaration occurs twice, because definitions of the context
    refer to the one of the context.  Nothing can be computed from it before
    the two are one again: `EXTENDS` and `M_elab.instantiated_body` do this
    first. *)
val closed_prop : M_t.mule Property.pfuncs

(** Property of an elaborated submodule: the positions of the definitions of
    its context whose names mean something else in the submodule.  No proof in
    it can name them, so they are always expanded there.  A copy of the
    submodule has no proofs, and does not have this property. *)
val hidden_prop : int list Property.pfuncs

(** Property of an elaborated module: the assumptions of the enclosing modules
    at the place where it is written.  Its proofs can use them, and no other
    assumption that the context of a copy contains. *)
val assumptions_prop : id list Property.pfuncs

(** The meanings of the names that are visible at a place of a module. *)
type 'a t

type 'a binding = {
  meaning : 'a;
  inherited : bool;
    (** from an enclosing module: visible, but not a name of this module *)
}

val empty : 'a t

(** The scope at the beginning of a submodule that is written at the place of
    the given scope. *)
val inherit_all : 'a t -> 'a t

val find : 'a t -> string -> 'a binding option

(** The meaning of a name that is not inherited. *)
val find_own : 'a t -> string -> 'a option

(** [add scope name x]: the module itself gives [name] the meaning
    [x], whatever it meant before. *)
val add : 'a t -> string -> 'a -> 'a t

(** [extend scope name x]: a module that is extended exports [name] with the
    meaning [x].  It replaces an inherited meaning, but not the one that
    another extended module gives to the name, as for SANY. *)
val extend : 'a t -> string -> 'a -> 'a t

(** The meanings of [inherited], the scope of the place where the submodule is
    written, that have no name in the submodule with the given scope. *)
val hidden : inherited:'a t -> 'a t -> 'a list
