(* What a unit of a module can refer to. *)
open Property
open Util.Coll


type origin = {
  id : string;
  extends : string list;
  parent : origin option;
}

(* The identifier of the property is fixed because modules can be written to
files and read again (`M_save.store_module`). *)
let origin_prop : origin pfuncs =
  Property.make
    ~uuid:"5b1c7a52-6a0e-4f6b-9d5e-2f0f6f1a9c34" "Module.Scope.origin"

let local_prop : unit pfuncs =
  Property.make
    ~uuid:"8d6a2a0e-3c1b-4a53-9a7f-6f0f2f7f2b11" "Module.Scope.local"

let root id = { id ; extends = [] ; parent = None }

(* `!` does not occur in the name of a module. *)
let submodule_id id name = id ^ "!" ^ name


(* By name, then by module; the flag says whether the name is exported. *)
type 'a names = ('a * bool) Sm.t Sm.t

let empty = Sm.empty

let modules names name =
  Option.value ~default:Sm.empty (Sm.find_opt name names)

let add names origin ~exported name x =
  Sm.add name (Sm.add origin.id (x, exported) (modules names name)) names

let own names origin name =
  Option.map fst (Sm.find_opt origin.id (modules names name))

let exported names id =
  Sm.fold (fun name modules found ->
      match Sm.find_opt id modules with
      | Some (x, true) -> (name, x) :: found
      | _ -> found) names []

let all names name =
  List.map (fun (_, (x, _)) -> x) (Sm.bindings (modules names name))

let visible ?(accessible = fun ~inside:_ _ _ -> true) names origin name =
  let modules = modules names name in
  let rec scope inside origin =
    let find id =
      match Sm.find_opt id modules with
      | Some (x, _) as found when accessible ~inside id x -> found
      | _ -> None in
    match find origin.id with
    | Some (x, _) -> [x]
    | None ->
        let extended = List.filter_map (fun id ->
            match find id with
            | Some (x, true) -> Some x
            | _ -> None) origin.extends in
        match extended, origin.parent with
        | [], Some parent -> scope (origin.id :: inside) parent
        | xs, _ -> List.sort_uniq compare xs
  in
  if Sm.is_empty modules then [] else scope [] origin


let%test_module _ = (module struct
  let base = root "Base"
  let m1 = { (root "M1") with extends = ["Base"] }
  let m2 = { (root "M2") with extends = ["Base"] }
  let main = { (root "Main") with extends = ["Base" ; "M1" ; "M2"] }
  let inner = { (root "Main!Inner") with parent = Some main }
  let names =
    let add origin exported name x names = add names origin ~exported name x in
    empty
    |> add base true "P" 1
    |> add m1 false "P" 2
    |> add m1 true "Q" 3
    |> add m2 true "Q" 4
    |> add main false "R" 5

  let%test "a local name is that of its module" = visible names m1 "P" = [2]
  let%test "and of no other" = visible names m2 "P" = [1]
  let%test "not of one that extends it" = visible names main "P" = [1]
  let%test "a module does not see what it does not extend" =
    visible names m2 "Q" = [4]
  let%test "two modules export the name" = visible names main "Q" = [3 ; 4]
  let%test "a submodule sees the enclosing module" =
    visible names inner "R" = [5] && visible names inner "P" = [1]
  let%test "but not what comes after it" =
    visible names inner "R"
      ~accessible:(fun ~inside _ x -> inside <> ["Main!Inner"] || x < 5) = []
  let%test "what a submodule extends hides the enclosing module" =
    visible names { inner with extends = ["M2"] } "Q" = [4]
  let%test "unknown name" = visible names main "S" = []
end)
