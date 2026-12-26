(** What a unit of a module can refer to.

    The units of the modules that a module extends are copied into it
    (`M_flatten`), and their names are resolved there (`M_elab`).  A copied
    unit must mean what it means in its own module, because its theorems are
    not proved again.  So it remembers the module where it is written, and
    its names are resolved among the names that this module can see: its own,
    the ones that the modules it extends export, and for a submodule those of
    the enclosing modules.  A name of another module, for example a `LOCAL`
    definition of a module that is extended before, is not one of them. *)

(** The module where a unit is written. *)
type origin = {
  id : string;
    (** [M] for the module of a file, [M!N] for the submodule [N] of [M] *)
  extends : string list;
    (** the modules that it extends, directly or not *)
  parent : origin option;
    (** the enclosing module *)
}

(** Property of the units of a flattened module. *)
val origin_prop : origin Property.pfuncs

(** Property of the assumptions and theorems that come from a `LOCAL INSTANCE`:
    their names are not visible in the modules that instantiate the module that
    contains it.  (A definition says itself that it is local.) *)
val local_prop : unit Property.pfuncs

(** The origin of a module that extends nothing. *)
val root : string -> origin

(** [submodule_id id name]: the submodule [name] of the module [id]. *)
val submodule_id : string -> string -> string

(** What the modules declare and define: for each module the names of type
    [string] with their meaning. *)
type 'a names

val empty : 'a names

(** [add names origin ~exported name x]: the last meaning of [name] in this
    module is [x]. *)
val add : 'a names -> origin -> exported:bool -> string -> 'a -> 'a names

(** The meaning that a module itself gives to a name. *)
val own : 'a names -> origin -> string -> 'a option

(** The names that the module with this identifier exports. *)
val exported : 'a names -> string -> (string * 'a) list

(** All meanings of a name, in all modules. *)
val all : 'a names -> string -> 'a list

(** [visible names origin name]: the meanings of [name] in the nearest scope
    that has one: the module itself, then the modules it extends, then the
    enclosing module.  Several different ones are an ambiguity, which only the
    caller can resolve, because it knows whether they are equal.
    [accessible ~inside id x] says whether the meaning [x] in the module [id]
    counts for a name that is written in the submodules [inside]. *)
val visible :
  ?accessible:(inside:string list -> string -> 'a -> bool) ->
  'a names -> origin -> string -> 'a list
