(* Flatten modules (i.e., remove `EXTENDS` statements).

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Property
open Util.Coll

open Expr.T
open Proof.T

open M_t


(* A module, and what is known of the place where it is written. *)
type located = {
  id : string;  (* see `M_scope.origin` *)
  mule : mule;
  env : env;
}
and env = {
  submodules : located list Sm.t;
    (* the submodules that are visible in the enclosing modules, by name; a
    name with several submodules is ambiguous *)
  above : Ss.t;
    (* the enclosing modules, and the modules that they extend *)
  parent : M_scope.origin option;
}

let no_env = { submodules = Sm.empty ; above = Ss.empty ; parent = None }

(* The tables contain the results of `extended` and `submodules`, by the `id` of
the module. *)
type modules = {
  files : modctx;
  extended_of : (string, located list) Hashtbl.t;
  submodules_of : (string, located list) Hashtbl.t;
}

let modules files =
  { files ;
    extended_of = Hashtbl.create 17 ;
    submodules_of = Hashtbl.create 17 }

let fail ~at fmt =
  Format.ksprintf (fun msg ->
      Errors.err ~at "%s" msg ;
      failwith ("Module.Flatten: " ^ msg)) fmt


let resolve modules env (name : Util.hint) =
  match Sm.find_opt name.core env.submodules with
  | Some [submodule] -> submodule
  | Some _ ->
      fail ~at:name
        "The name %s is ambiguous: two of the extended modules contain a \
         submodule with this name." name.core
  | None ->
      match Sm.find_opt name.core modules.files with
      | Some mule -> { id = name.core ; mule ; env = no_env }
      | None -> fail ~at:name "Unknown module %S" name.core


(* The units that are written in the module.  A module that was read from a
`.xtla` file contains the units of the modules that it extends already. *)
let own_units { id ; mule ; _ } =
  let units = match mule.core.stage with
    | Final final -> final.final_named
    | _ -> mule.core.body
  in
  List.filter (fun mu ->
      match query mu M_scope.origin_prop with
      | Some origin -> origin.M_scope.id = id
      | None -> true) units


(* What a unit of an extended module is in the module that extends it. *)
let rec export mu = match mu.core with
  | Constants _ | Recursives _ | Variables _ | Axiom _ | Anoninst _ ->
      Some mu
  | Definition (df, wd, vis, ex) ->
      let wd = if ex = Local then Builtin else wd in
      Some (Definition (df, wd, vis, ex) @@ mu)
  | Mutate _ -> None
  | Theorem (nm, sq, naxs, _, prf_orig, summ) ->
      let prf = Omitted (Elsewhere (Util.get_locus mu)) @@ mu in
      Some (Theorem (nm, sq, naxs, prf, prf_orig, summ) @@ mu)
  | Submod m ->
      let body = List.filter_map export m.core.body in
      Some (Submod ({ m.core with body } @@ m) @@ mu)


(* The modules that `m` extends, directly or not, each of them once and after
those that it extends itself.  `path` contains the modules that extend `m`. *)
let rec extended modules path m =
  match Hashtbl.find_opt modules.extended_of m.id with
  | Some ms -> ms
  | None ->
      let path = m.id :: path in
      let add ms (name : Util.hint) =
        let ex = resolve modules m.env name in
        if List.mem ex.id path then
          fail ~at:name
            "Circular dependency: the module %s extends itself." name.core ;
        let new_ones = List.filter
            (fun ex -> not (List.exists (fun x -> x.id = ex.id) ms))
            (extended modules path ex @ [ex]) in
        ms @ new_ones
      in
      let ms = List.fold_left add [] m.mule.core.extendees in
      Hashtbl.replace modules.extended_of m.id ms ;
      ms


let origin modules m = {
  M_scope.id = m.id ;
  extends = List.map (fun ex -> ex.id) (extended modules [] m) ;
  parent = m.env.parent
}


(* The submodules of `m`, each with the submodules that are visible where it
is written. *)
let rec submodules modules m =
  match Hashtbl.find_opt modules.submodules_of m.id with
  | Some subs -> subs
  | None ->
      let subs = find_submodules modules m in
      Hashtbl.replace modules.submodules_of m.id subs ;
      subs

and find_submodules modules m : located list =
  let extended = extended modules [] m in
  let exported = List.fold_left (fun subs ex ->
      List.fold_left (fun subs sub ->
          let name = sub.mule.core.name.core in
          let others = Option.value ~default:[] (Sm.find_opt name subs) in
          Sm.add name (sub :: others) subs)
        subs (submodules modules ex))
      Sm.empty extended in
  let env = {
    submodules =
      Sm.union (fun _ exported _ -> Some exported) exported m.env.submodules ;
    above =
      List.fold_left (fun above ex -> Ss.add ex.id above)
        (Ss.add m.id m.env.above) extended ;
    parent = Some (origin modules m)
  } in
  let (_, subs) = List.fold_left (fun (env, subs) mu ->
      match mu.core with
      | Submod mule ->
          let name = mule.core.name.core in
          let sub = { id = M_scope.submodule_id m.id name ; mule ; env } in
          ({ env with submodules = Sm.add name [sub] env.submodules },
           sub :: subs)
      | _ -> (env, subs)) (env, []) (own_units m) in
  List.rev subs


let rec flatten_located modules m : mule =
  let extension = List.concat_map (fun ex ->
      if Ss.mem ex.id m.env.above then []
      else List.filter_map export (units modules ex))
      (extended modules [] m) in
  { m.mule.core with body = extension @ units modules m ; stage = Flat }
    @@ m.mule


(* The units that are written in the module, with flattened submodules. *)
and units modules m =
  let origin = origin modules m in
  let (_, mus) = List.fold_left_map (fun subs mu ->
      let (subs, core) = match mu.core, subs with
        | Submod _, sub :: subs -> (subs, Submod (flatten_located modules sub))
        | core, _ -> (subs, core)
      in
      (subs, assign (core @@ mu) M_scope.origin_prop origin))
      (submodules modules m) (own_units m) in
  mus


let flatten modules mule =
  flatten_located modules { id = mule.core.name.core ; mule ; env = no_env }
