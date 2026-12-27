(* What the names of a module mean. *)
open Util.Coll


type id = string * int

(* The identifiers of the properties are fixed because modules can be written
to files and read again (`M_save.store_module`). *)
let unit_prop : id Property.pfuncs =
  Property.make
    ~uuid:"3a9d2f64-1c7b-4e0a-b1d5-7e2c9a4f8b16" "Module.Scope.unit"

module Units = Map.Make (struct
  type t = id
  let compare = compare
end)

(* `!` does not occur in the name of a module. *)
let submodule_id id name = id ^ "!" ^ name

let is_submodule id = String.contains id '!'

let local_prop : unit Property.pfuncs =
  Property.make
    ~uuid:"8d6a2a0e-3c1b-4a53-9a7f-6f0f2f7f2b11" "Module.Scope.local"

(* `$` does not occur in an identifier. *)
let unsalted name =
  match String.index_opt name '$' with
  | Some i -> String.sub name 0 i
  | None -> name

type kind = Declaration | Definition | Fact_name
type meaning = { position : int; kind : kind }

let closed_prop : M_t.mule Property.pfuncs =
  Property.make
    ~uuid:"0c0e7d1e-6a53-4b0c-8d0b-0f9f3f1f6a27" "Module.Scope.closed"


type 'a binding = {
  meaning : 'a;
  inherited : bool;
}

type 'a t = 'a binding Sm.t

let empty = Sm.empty

let inherit_all scope = Sm.map (fun b -> { b with inherited = true }) scope

let find scope name = Sm.find_opt name scope

let find_own scope name =
  match find scope name with
  | Some { meaning ; inherited = false ; _ } -> Some meaning
  | _ -> None

let add scope name x = Sm.add name { meaning = x ; inherited = false } scope

let extend scope name x =
  if find_own scope name = None then add scope name x
  else scope


let%test_module _ = (module struct
  let outer = add empty "P" 1
  let inner = inherit_all outer
  let meaning scope name =
    Option.map (fun b -> b.meaning) (find scope name)

  let%test "a submodule sees the enclosing module" =
    meaning inner "P" = Some 1 && find_own inner "P" = None
  let%test "but not what comes after it" =
    meaning (inherit_all outer) "Q" = None
    && meaning (add outer "Q" 3) "Q" = Some 3
  let%test "what it extends hides the enclosing module" =
    find_own (extend inner "P" 4) "P" = Some 4
  let%test "the first extended module gives the meaning" =
    find_own (extend (extend inner "P" 4) "P" 5) "P" = Some 4
  let%test "names of local units" =
    unsalted "I!H$3$12" = "I!H" && unsalted "H" = "H"
end)
