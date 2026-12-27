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

let outer_prop : (string * meaning) list Property.pfuncs =
  Property.make
    ~uuid:"0c0e7d1e-6a53-4b0c-8d0b-0f9f3f1f6a27" "Module.Scope.outer"


type 'a binding = {
  meaning : 'a;
  others : 'a list;
  exported : bool;
  inherited : bool;
}

type 'a t = 'a binding Sm.t

let empty = Sm.empty

let inherit_all scope = Sm.map (fun b -> { b with inherited = true }) scope

let find scope name = Sm.find_opt name scope

let add scope ~exported name x =
  Sm.add name { meaning = x ; others = [] ; exported ; inherited = false } scope

let extend ~same scope name x =
  match find scope name with
  | Some b when not b.inherited ->
      if List.exists (same x) (b.meaning :: b.others) then scope
      else Sm.add name { b with others = b.others @ [x] } scope
  | _ -> add scope ~exported:true name x

let exported scope =
  Sm.fold (fun name b found ->
      if b.exported && not b.inherited
      then List.map (fun x -> (name, x)) (b.meaning :: b.others) @ found
      else found) scope []


let%test_module _ = (module struct
  let same = Int.equal
  let outer =
    add (add empty ~exported:true "P" 1) ~exported:false "L" 2
  let inner = inherit_all outer
  let meanings scope name =
    match find scope name with
    | Some b -> b.meaning :: b.others
    | None -> []

  let%test "a submodule sees the enclosing module" =
    meanings inner "P" = [1] && meanings inner "L" = [2]
  let%test "but not what comes after it" =
    meanings (inherit_all outer) "Q" = []
    && meanings (add outer ~exported:true "Q" 3) "Q" = [3]
  let%test "and exports nothing of it" = exported inner = []
  let%test "what it extends hides the enclosing module" =
    let scope = extend ~same inner "P" 4 in
    meanings scope "P" = [4] && exported scope = ["P", 4]
  let%test "the same meaning twice is one meaning" =
    meanings (extend ~same (extend ~same inner "P" 4) "P" 4) "P" = [4]
  let%test "two extended modules with different meanings" =
    let scope = extend ~same (extend ~same empty "P" 4) "P" 5 in
    meanings scope "P" = [4 ; 5] && exported scope = ["P", 4 ; "P", 5]
  let%test "a local name is not exported" =
    exported outer = ["P", 1]
  let%test "names of local units" =
    unsalted "I!H$3$12" = "I!H" && unsalted "H" = "H"
end)
