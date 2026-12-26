(* Random expressions. See the interface. *)
open Tlapm_lib
module Deque = Util.Deque
open Property
open Expr.T

module B = Builtin


type identifier = {
    level : int ;
    arity : int ;
    first_order : bool ;
    max_argument : int ;
}

type scope = identifier option list

let constant = { level = 0 ; arity = 0 ; first_order = false ; max_argument = 0 }
let variable = { constant with level = 1 }


let hint s: Util.hint = noprops s
let apply b args = noprops (Apply (noprops (Internal b), args))

let choose st xs = List.nth xs (Random.State.int st (List.length xs))
let bool st = Random.State.bool st


(* The indices of the identifiers that satisfy `p`. *)
let identifiers scope p =
    List.concat (List.mapi (fun k id -> match id with
        | Some id when p id -> [(k + 1, id)]
        | _ -> []) scope)


(* Whether the constructs that only the rules for `\EE` and `\AA` read are
generated. *)
let rich = ref false

let strings = ["0"; "a"; "b"]

let rec expr st scope ~level ~depth =
    let sub ?(scope=scope) level = expr st scope ~level ~depth:(depth - 1) in
    let atom () =
        match identifiers scope (fun id -> id.arity = 0 && id.level <= level) with
        | ids when ids <> [] && Random.State.int st 6 > 0 ->
            noprops (Ix (fst (choose st ids)))
        | _ ->
            noprops (choose st [Internal B.TRUE; Internal B.FALSE; Num ("0", "")]) in
    let bound = Some constant :: scope in
    let domain level =
        if bool st then No_domain
        else Domain (noprops (SetEnum [sub level; sub level])) in
    (* `=` does not take temporal formulas *)
    let value = min level 2 in
    let boolean = [
        (3, fun () -> apply B.Eq [sub value; sub value]);
        (1, fun () -> apply B.Neq [sub value; sub value]);
        (2, fun () -> apply B.Conj [sub level; sub level]);
        (2, fun () -> apply B.Disj [sub level; sub level]);
        (1, fun () -> apply B.Implies [sub level; sub level]);
        (1, fun () -> apply B.Equiv [sub level; sub level]);
        (2, fun () -> apply B.Neg [sub level]);
        (1, fun () -> noprops (List (And, [sub level; sub level; sub level])));
        (1, fun () -> noprops (List (Or, [sub level; sub level])));
        (1, fun () -> noprops (Quant (
            (if bool st then Forall else Exists),
            [(hint "b", Constant, domain value)], sub ~scope:bound level)));
        ] in
    let values = [
        (1, fun () -> noprops (If (sub value, sub value, sub value)));
        (1, fun () -> noprops (Case (
            [(sub value, sub value); (sub value, sub value)],
            if bool st then Some (sub value) else None)));
        (1, fun () -> noprops (Choose (hint "b", None, sub ~scope:bound value)));
        ] in
    let applications =
        match identifiers scope (fun id -> id.arity > 0 && id.level <= level) with
        | [] -> []
        | ids ->
            [((if !rich then 12 else 5), fun () ->
                let (n, id) = choose st ids in
                let arg () = sub (min level id.max_argument) in
                let args =
                    if id.first_order then begin
                        let ops = identifiers scope (fun id ->
                            id.arity = 1 && id.level <= level) in
                        let op =
                            if ops <> [] && bool st then
                                noprops (Ix (fst (choose st ops)))
                            else
                                operator st scope ~level:value
                                    ~depth:(depth - 1) in
                        op :: List.init (id.arity - 1) (fun _ -> arg ())
                    end else
                        List.init id.arity (fun _ -> arg ()) in
                noprops (Apply (noprops (Ix n), args)))] in
    let lets = [
        (1, fun () ->
            let e = body st scope ~level:value ~depth:(depth - 1) in
            let d = noprops (Operator (hint "L", e)) in
            let id = definition scope e in
            if id.level > level then atom ()
            else noprops (Let ([d], sub ~scope:(Some id :: scope) level)));
        ] in
    let modal = List.concat [
        if level < 1 then [] else [
            (2, fun () -> apply B.ENABLED [sub 2]);
            ];
        if level < 2 then [] else [
            (4, fun () -> apply B.Prime [sub 1]);
            (1, fun () -> apply B.UNCHANGED [sub 1]);
            (1, fun () -> noprops (Sub (
                (if bool st then Box else Dia), sub 2, sub 1)));
            (1, fun () -> apply B.Cdot [sub 2; sub 2]);
            ];
        if level < 3 then [] else [
            (3, fun () -> apply (B.Box true) [sub (choose st [1; 3])]);
            (2, fun () -> apply B.Diamond [sub (choose st [1; 3])]);
            (1, fun () -> apply B.Leadsto [sub 1; sub 1]);
            (1, fun () -> noprops (Tsub (
                (if bool st then Box else Dia), sub 2, sub 1)));
            (1, fun () -> noprops (Fair (
                (if bool st then Weak else Strong), sub 1, sub 2)));
            ];
        ] in
    let more = if not !rich then [] else
        more st scope ~level ~value ~sub ~domain in
    if depth = 0 || Random.State.int st 8 = 0 then
        atom ()
    else begin
        let all =
            List.concat [boolean; values; applications; lets; modal; more] in
        let total = List.fold_left (fun n (k, _) -> n + k) 0 all in
        let rec pick n = function
            | (k, f) :: rest -> if n < k then f () else pick (n - k) rest
            | [] -> assert false in
        pick (Random.State.int st total) all
    end

and more st scope ~level ~value ~sub ~domain =
    let bound = Some constant :: scope in
    let e e = noprops e in
    let string () = e (String (choose st strings)) in
    let label () = choose st strings in
    let some n f = List.init (Random.State.int st n) (fun _ -> f ()) in
    let two f = let x = f () in let y = f () in (x, y) in
    let value () = sub value in
    let number () =
        choose st [e (Num ("0", "")); e (Num ("1", "")); e (Num ("0", "1"))] in
    (* a list of bounds, and the scope of its body *)
    let bounds ~all =
        let n = 1 + Random.State.int st 2 in
        let dom () = if all then Domain (value ()) else domain level in
        let first = dom () in
        let bs = List.init n (fun k ->
            (hint (Printf.sprintf "b%d" k), Constant,
             if k = 0 then first
             else if first <> No_domain && Random.State.int st 3 = 0 then Ditto
             else dom ())) in
        (bs, List.init n (fun _ -> Some constant) @ scope) in
    let quantified q =
        let n = 1 + Random.State.int st 2 in
        let scope = List.init n (fun _ -> Some variable) @ scope in
        e (Tquant (q, List.init n (fun k -> hint (Printf.sprintf "v%d" k)),
            sub ~scope (choose st [1; 3; 3]))) in
    let quantifier () = if bool st then Forall else Exists in
    let uninterpreted = [
        B.STRING; B.BOOLEAN; B.Nat; B.Int; B.SUBSET; B.UNION; B.DOMAIN;
        B.Uminus; B.Len; B.Head; B.Subseteq; B.Notmem; B.Mem; B.Setminus;
        B.Cap; B.Cup; B.Plus; B.Minus; B.Times; B.Lteq; B.Lt; B.Gteq; B.Gt;
        B.Range; B.Append; B.SubSeq ] in
    List.concat [
        [
        (1, string);
        (1, number);
        (1, fun () -> e (Tuple (some 3 value)));
        (1, fun () -> e (Record [(label (), value ()); (label (), value ())]));
        (1, fun () -> e (Dot (value (), label ())));
        (1, fun () ->
            let (a, b) = two value in e (FcnApp (a, b :: some 2 value)));
        (1, fun () ->
            let path () = if bool st then Except_dot (label ())
                else Except_apply (value ()) in
            let point () = (path () :: some 2 path, value ()) in
            e (Except (value (), point () :: some 2 point)));
        (1, fun () -> let (a, b) = two value in e (Arrow (a, b)));
        (1, fun () -> let (a, b) = two value in e (Product [a; b]));
        (1, fun () -> e (Rect [(label (), value ()); (label (), value ())]));
        (1, fun () ->
            let (bs, scope) = bounds ~all:true in
            e (Fcn (bs, sub ~scope (min level 2))));
        (1, fun () ->
            let (bs, scope) = bounds ~all:true in
            e (SetOf (sub ~scope (min level 2), bs)));
        (1, fun () ->
            e (SetSt (hint "b", value (), sub ~scope:bound (min level 2))));
        (1, fun () ->
            e (Choose (hint "b", Some (value ()),
                sub ~scope:bound (min level 2))));
        (2, fun () ->
            let (bs, scope) = bounds ~all:false in
            e (Quant (quantifier (), bs, sub ~scope level)));
        (3, fun () ->
            let b = choose st uninterpreted in
            let n = match b with
                | B.STRING | B.BOOLEAN | B.Nat | B.Int -> 0
                | B.SUBSET | B.UNION | B.DOMAIN | B.Uminus | B.Len | B.Head -> 1
                | B.SubSeq -> 3
                | _ -> 2 in
            if n = 0 then e (Internal b)
            else apply b (List.init n (fun _ -> value ())));
        (1, fun () -> apply B.Unprimable [sub 0]);
        (1, fun () -> e (List (Refs, some 3 (fun () -> sub level))));
        (1, fun () -> sequent st scope ~level ~sub);
        ];
        if level < 1 then [] else [
            (* ENABLED of an instantiated module *)
            (1, fun () ->
                let n = 1 + Random.State.int st 2 in
                let scope = List.init n (fun _ -> Some constant) @ scope in
                Expr.Wrapper.make ~enabled:true
                    (List.init n (fun k ->
                        (hint (Printf.sprintf "e%d" k), Shape_expr)))
                    (sub ~scope 1));
            ];
        if level < 3 then [] else [
            (4, fun () -> quantified Exists);
            (4, fun () -> quantified Forall);
            ];
        ]

(* ASSUME ... PROVE as a formula, with constants *)
and sequent st scope ~level ~sub =
    let rec go scope hs = function
        | 0 ->
            noprops (Sequent {
                context = Deque.of_list (List.rev hs) ;
                active = sub ~scope level })
        | n ->
            let (h, id) = match Random.State.int st 3 with
                | 0 ->
                    (Fact (sub ~scope level,
                        (if bool st then Visible else Hidden), NotSet), None)
                | 1 ->
                    (Fresh (hint "k", Shape_expr, Constant, Unbounded),
                     Some constant)
                | _ ->
                    (Fresh (hint "k", Shape_expr, Constant,
                        Bounded (sub ~scope 0, Visible)), Some constant) in
            go (id :: scope) (noprops h :: hs) (n - 1) in
    go scope [] (1 + Random.State.int st 2)

(* An expression in which the innermost identifier occurs in the scope of a
modal operator, if the level allows it *)
and modal_occurrence st scope ~level =
    let p = noprops (Ix 1) in
    let sub level = expr st scope ~level ~depth:1 in
    let equal a b = apply B.Eq [a; b] in
    let prime a = apply B.Prime [a] in
    match level, Random.State.int st 4 with
    | 0, _ -> equal p (sub 0)
    | 1, 0 | _, 1 -> apply B.ENABLED [equal (prime (sub 1)) p]
    | 1, _ -> apply B.ENABLED [equal (prime p) (sub 2)]
    | 2, _ | 3, 0 -> equal (prime p) (sub 2)
    | _, 2 -> apply (B.Box true) [equal p (sub 1)]
    | _ -> noprops (Tsub (Box, sub 2, p))

and operator st scope ~level ~depth =
    let scope = Some constant :: scope in
    let body =
        if Random.State.int st 3 = 0 then modal_occurrence st scope ~level
        else expr st scope ~level ~depth in
    noprops (Lambda ([(hint "p", Shape_expr)], body))

and body st scope ~level ~depth =
    match Random.State.int st 4 with
    | 0 -> expr st scope ~level ~depth
    | 1 | 2 -> operator st scope ~level ~depth
    | _ ->
        let f = { constant with arity = 1 ; max_argument = 1 } in
        noprops (Lambda (
            [(hint "F", Shape_op 1); (hint "p", Shape_expr)],
            expr st (Some constant :: Some f :: scope) ~level ~depth))

(* Whether an argument of the operator can be under a modal operator. *)
and has_modal scope e =
    let found = ref false in
    let visitor = object (self)
        inherit [int] Expr.Visit.iter as super
        method expr (((bound: int), cx) as scx) e =
            match e.core with
            | Internal b when B.is_modal b -> found := true
            | Sub _ | Tsub _ | Fair _ -> found := true
            | Ix n when n > Deque.size cx ->
                begin match List.nth_opt scope (n - Deque.size cx - 1) with
                | Some (Some id) when id.arity > 0 && id.max_argument < 2 ->
                    found := true
                | _ -> ()
                end
            | Apply (op, args) ->
                self#expr scx op;
                List.iter (self#expr scx) args
            | _ -> super#expr (bound, cx) e
    end in
    visitor#expr (0, Deque.empty) e;
    !found

and definition scope e =
    let (arity, first_order) = match e.core with
        | Lambda (vs, _) -> (List.length vs, List.exists (fun (_, shp) ->
            shp <> Shape_expr) vs)
        | _ -> (0, false) in
    (* the greatest level of what occurs in the body *)
    let level = ref 0 in
    let raise_to n = level := max n !level in
    let visitor = object (self)
        inherit [unit] Expr.Visit.iter as super
        method expr (((), cx) as scx) e =
            match e.core with
            | Apply ({core = Internal B.ENABLED}, [a]) ->
                raise_to 1;
                let outer = !level in
                self#expr scx a;
                (* the levels above 1 are within ENABLED *)
                level := min !level (max outer 1)
            | Internal (B.Prime | B.StrongPrime | B.UNCHANGED | B.Cdot)
            | Sub _ -> raise_to 2; super#expr scx e
            | Internal (B.Box _ | B.Diamond | B.Leadsto | B.Actplus)
            | Tsub _ | Fair _ -> raise_to 3; super#expr scx e
            | Ix n when n > Deque.size cx ->
                begin match List.nth_opt scope (n - Deque.size cx - 1) with
                | Some (Some id) -> raise_to id.level
                | _ -> ()
                end
            | Apply (op, args) ->
                self#expr scx op;
                List.iter (self#expr scx) args
            | _ -> super#expr scx e
    end in
    visitor#expr ((), Deque.empty) e;
    { level = !level ; arity ; first_order ;
      max_argument = if first_order || has_modal scope e then 1 else 2 }


let infix = function
    | B.Eq -> "=" | B.Neq -> "#" | B.Conj -> "/\\" | B.Disj -> "\\/"
    | B.Implies -> "=>" | B.Equiv -> "<=>" | B.Cdot -> "\\cdot"
    | B.Leadsto -> "~>" | B.Mem -> "\\in"
    | b -> failwith (B.builtin_to_string b)

(* A name `I()!D`: the parts around the parentheses. *)
let instance_name name =
    match String.index_opt name '(' with
    | None -> None
    | Some n -> Some (String.sub name 0 n,
        String.sub name (n + 2) (String.length name - n - 2))

let rec text names e =
    let sub = text names in
    let fresh () = Printf.sprintf "b%d" (List.length names) in
    let juxtapose sep es = "(" ^ String.concat sep (List.map sub es) ^ ")" in
    match e.core with
    | Ix n ->
        (* the definition of an instance with a parameter, as an operator *)
        begin match instance_name (List.nth names (n - 1)) with
        | Some (before, after) ->
            let b = fresh () in
            Printf.sprintf "LAMBDA %s : %s(%s)%s" b before b after
        | None -> List.nth names (n - 1)
        end
    | Num (n, _) -> n
    | Internal B.TRUE -> "TRUE"
    | Internal B.FALSE -> "FALSE"
    | Apply ({core = Internal b}, [a]) ->
        begin match b with
        | B.Neg -> "(~" ^ sub a ^ ")"
        | B.Prime -> "((" ^ sub a ^ ")')"
        | B.ENABLED -> "(ENABLED (" ^ sub a ^ "))"
        | B.UNCHANGED -> "(UNCHANGED (" ^ sub a ^ "))"
        | B.Box _ -> "([](" ^ sub a ^ "))"
        | B.Diamond -> "(<>(" ^ sub a ^ "))"
        | _ -> failwith (B.builtin_to_string b)
        end
    | Apply ({core = Internal b}, es) -> juxtapose (" " ^ infix b ^ " ") es
    | Apply (op, args) ->
        let applied name args = if args = [] then name else
            name ^ "(" ^ String.concat ", " (List.map sub args) ^ ")" in
        let name = match op.core with
            | Ix n -> instance_name (List.nth names (n - 1))
            | _ -> None in
        begin match name, args with
        | Some (before, after), a :: args ->
            applied (applied before [a] ^ after) args
        | _ -> applied (sub op) args
        end
    | List (And, es) -> juxtapose " /\\ " es
    | List (Or, es) -> juxtapose " \\/ " es
    | If (p, a, b) ->
        Printf.sprintf "(IF %s THEN %s ELSE %s)" (sub p) (sub a) (sub b)
    | Case (arms, other) ->
        let arm (p, a) = sub p ^ " -> " ^ sub a in
        "(CASE " ^ String.concat " [] " (List.map arm arms)
        ^ (match other with
            | None -> ""
            | Some e -> " [] OTHER -> " ^ sub e) ^ ")"
    | SetEnum es -> "{" ^ String.concat ", " (List.map sub es) ^ "}"
    | Quant (q, [(_, _, dom)], e) ->
        let b = fresh () in
        Printf.sprintf "(%s %s%s : %s)"
            (match q with Forall -> "\\A" | Exists -> "\\E") b
            (match dom with
                | Domain d -> " \\in " ^ sub d
                | No_domain | Ditto -> "")
            (text (b :: names) e)
    | Choose (_, None, e) ->
        let b = fresh () in
        Printf.sprintf "(CHOOSE %s : %s)" b (text (b :: names) e)
    | Let ([d], e) ->
        let b = fresh () in
        let (parameters, body) = match d.core with
            | Operator (_, body) -> definition_text names body
            | _ -> failwith "definition" in
        Printf.sprintf "(LET %s%s == %s IN %s)" b parameters body
            (text (b :: names) e)
    | Lambda ([(_, Shape_expr)], e) ->
        let b = fresh () in
        Printf.sprintf "LAMBDA %s : %s" b (text (b :: names) e)
    | Sub (Box, a, v) -> Printf.sprintf "([%s]_(%s))" (sub a) (sub v)
    | Sub (Dia, a, v) -> Printf.sprintf "(<<%s>>_(%s))" (sub a) (sub v)
    | _ -> failwith "Generate.text"

and definition_text names e =
    match e.core with
    | Lambda (vs, body) ->
        let ps = List.mapi (fun k _ ->
            Printf.sprintf "p%d" (List.length names + k)) vs in
        let shown = List.map2 (fun p (_, shp) -> match shp with
            | Shape_expr -> p
            | Shape_op _ -> p ^ "(_)") ps vs in
        ("(" ^ String.concat ", " shown ^ ")",
         text (List.rev_append ps names) body)
    | _ -> ("", text names e)
