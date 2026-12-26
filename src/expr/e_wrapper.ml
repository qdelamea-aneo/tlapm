(* The forms of `ENABLED` and `\cdot` that module instantiation produces. See
the interface. *)
open Property
open E_t


let enabled_name = "$EnabledWrapper"
let cdot_name = "$CdotWrapper"
let unshifted = "_"


let is_name (s: string): bool =
    s = enabled_name || s = cdot_name


let level_of_name (s: string): int option =
    if s = enabled_name then Some 1
    else if s = cdot_name then Some 2
    else None


let is_reserved (name: string): bool =
    let last = match String.rindex_opt name '!' with
        | None -> name
        | Some i -> String.sub name (i + 1) (String.length name - i - 1) in
    is_name last || last = "EnabledWrapper" || last = "CdotWrapper"


type t = {
    enabled : bool ;
    params : (Util.hint * shape) list ;
    body : expr ;
    shifted : bool ;
}


let of_expr (e: expr): t option =
    let make enabled lambda =
        match lambda.core with
        | Lambda (params, body) ->
            let shifted = match params with
                | (nm, _) :: _ -> nm.core <> unshifted
                | [] -> true in
            Some {enabled; params; body; shifted}
        | _ -> None in
    match e.core with
    | Apply ({core=Internal Builtin.ENABLED}, [lambda]) -> make true lambda
    | Apply ({core=Internal Builtin.Cdot}, [lambda]) -> make false lambda
    | Apply ({core=Opaque s}, [lambda]) when s = enabled_name ->
        make true lambda
    | Apply ({core=Opaque s}, [lambda]) when s = cdot_name ->
        make false lambda
    | _ -> None


let is_wrapper (e: expr): bool =
    match e.core with
    | Apply ({core=Opaque s}, _) -> is_name s
    | _ -> false


let make ~enabled params body =
    let op = Opaque (if enabled then enabled_name else cdot_name) in
    noprops (Apply (noprops op, [noprops (Lambda (params, body))]))


let context (cx: ctx) (w: t): ctx =
    if w.shifted then
        Deque.append_list cx (List.map
            (fun (nm, shp) -> Fresh (nm, shp, Constant, Unbounded) @@ nm)
            w.params)
    else
        cx


let with_body (e: expr) (body: expr): expr =
    match e.core with
    | Apply (op, [{core=Lambda (params, _)} as lambda]) ->
        Apply (op, [Lambda (params, body) @@ lambda]) @@ e
    | _ -> invalid_arg "Expr.Wrapper.with_body"


let cdot_parts (body: expr): (expr * expr) option =
    match body.core with
    | Tuple [b1; b2] -> Some (b1, b2)
    | _ -> None


let to_operator (w: t) (e: expr): expr =
    assert w.shifted;
    let bounds = List.map (fun (nm, _) -> (nm, Constant, No_domain)) w.params in
    let apply b args = noprops (Apply (noprops (Internal b), args)) in
    let body =
        if w.enabled then
            apply Builtin.ENABLED [w.body]
        else match cdot_parts w.body with
            | Some (b1, b2) -> apply Builtin.Cdot [b1; b2]
            | None ->
                Util.eprintf ~at:e "%s"
                    "Unexpected form of an instantiated `\\cdot`.";
                failwith "Expr.Wrapper.to_operator" in
    let e_ = noprops (Quant (Exists, bounds, body)) in
    match Util.query_locus e with
    | Some locus -> Util.set_locus e_ locus
    | None -> e_


let%test_module "names" = (module struct
    let%test "reserved names" =
        List.for_all is_reserved
            ["EnabledWrapper"; "A!B!CdotWrapper"; enabled_name;
             "R!" ^ cdot_name]
        && not (List.exists is_reserved
            [""; "EnabledWrapper2"; "EnabledWrapper!x"; "MyEnabledWrapper"])

    let%test "names of the operators" =
        is_name enabled_name && is_name cdot_name
        && not (is_name "EnabledWrapper")
        && not (is_name ("R!" ^ enabled_name))
end)
