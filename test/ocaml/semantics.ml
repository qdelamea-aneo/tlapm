(* Evaluation of TLA+ expressions in finite models. See the interface. *)
open Tlapm_lib
module Deque = Util.Deque
open Property
open Expr.T

module B = Builtin


type value = Bool of bool | Num of int | Set of value list

let rec show_value = function
    | Bool true -> "TRUE"
    | Bool false -> "FALSE"
    | Num n -> string_of_int n
    | Set vs -> "{" ^ String.concat ", " (List.map show_value vs) ^ "}"

let universe = [Bool false; Bool true; Num 0]

let set vs = Set (List.sort_uniq compare vs)


type state = value list
type world = { states : state array ; loop : int ; i : int }

let world states loop i = { states ; loop ; i }

let current w = w.states.(w.i)
let index w = w.i

let next w =
    { w with i = if w.i + 1 < Array.length w.states then w.i + 1 else w.loop }

(* The same behavior, with a loop of at least two states, so that another
variable can change at every step. *)
let unroll w =
    let n = Array.length w.states in
    if w.loop < n - 1 then w
    else { w with states = Array.append w.states [| w.states.(n - 1) |] }

let map_states f w =
    { w with states = Array.mapi (fun i _ -> f { w with i }) w.states }

let suffixes w =
    let rec go seen w =
        if List.mem w.i seen then [] else w :: go (w.i :: seen) (next w) in
    go [] w

(* the step from `s` to `t` *)
let step s t = { states = [| s; t |] ; loop = 1 ; i = 0 }


type meaning = Meaning of (meaning list -> world -> value)

let constant v = Meaning (fun _ _ -> v)
let variable k = Meaning (fun _ w -> List.nth (current w) k)

exception Unsupported of string
let unsupported s = raise (Unsupported s)

type interpretation = {
    choose : value list -> value ;
    symbol : string -> meaning ;
    propositional : bool ;
    rigid_variables : bool ;
}

type environment = meaning list


(* All lists of `n` elements of `xs`. *)
let rec tuples n xs =
    if n = 0 then [[]]
    else List.concat_map (fun t -> List.map (fun x -> x :: t) xs)
        (tuples (n - 1) xs)

let states_like w = tuples (List.length (current w)) universe


let rec eval i env e w : value =
    let value e = eval i env e w in
    let truth e = holds i env e w in
    match Expr.Wrapper.of_expr e with
    | Some wrapper -> Bool (wrapper_holds i env wrapper w)
    | None ->
    match e.core with
    | Num (n, "") -> Num (int_of_string n)
    | Ix _ | Opaque _ | Internal _ | Lambda _ ->
        let Meaning f = meaning i env e in f [] w
    | Apply ({core=Internal b}, args) -> builtin i env b args w
    | Apply (op, args) ->
        let Meaning f = meaning i env op in
        f (List.map (meaning i env) args) w
    | Parens (e, _) | With (e, _) -> value e
    | If (p, a, b) -> if truth p then value a else value b
    | List (And, es) -> Bool (List.for_all truth es)
    | List (Or, es) -> Bool (List.exists truth es)
    | List (Refs, [e]) -> value e
    | List (Refs, es) -> Bool (List.for_all truth es)
    | Let (ds, e) ->
        let env = List.fold_left (fun env d -> define i env d :: env) env ds in
        eval i env e w
    | Quant (q, bs, e) ->
        let envs = bounds i env bs w in
        let body env = holds i env e w in
        Bool (match q with
            | Forall -> List.for_all body envs
            | Exists -> List.exists body envs)
    | Choose (_, dom, e) ->
        let values = match dom with
            | None -> universe
            | Some dom -> elements (value dom) in
        i.choose (List.filter
            (fun v -> holds i (constant v :: env) e w) values)
    | Case (arms, other) ->
        let values = List.filter_map
            (fun (p, a) -> if truth p then Some (value a) else None) arms in
        begin match values, other with
        | [], Some e -> value e
        | _ -> i.choose (List.sort_uniq compare values)
        end
    | SetEnum es -> set (List.map value es)
    | Tquant _ -> unsupported "temporal quantifier"
    | Sub (Box, a, v) -> Bool (truth a || unchanged i env v w)
    | Sub (Dia, a, v) -> Bool (truth a && not (unchanged i env v w))
    | Tsub (Box, a, v) ->
        Bool (List.for_all (fun w ->
            holds i env a w || unchanged i env v w) (suffixes w))
    | Tsub (Dia, a, v) ->
        Bool (List.exists (fun w ->
            holds i env a w && not (unchanged i env v w)) (suffixes w))
    | Fair (op, v, a) ->
        (* The suffixes of a suffix in the loop are the points that occur
        infinitely often. *)
        let recurrent =
            List.filter (fun w -> w.i >= w.loop) (suffixes w) in
        let step w = holds i env a w && not (unchanged i env v w) in
        let enabled w =
            List.exists (fun t -> holds i env a (step_to w t)
                && not (unchanged i env v (step_to w t))) (states_like w) in
        let often = match op with
            | Weak -> List.for_all enabled recurrent
            | Strong -> List.exists enabled recurrent in
        Bool (not often || List.exists step recurrent)
    | Sequent sq -> Bool (sequent i env sq w)
    | Bang _ | QuantTuply _ | ChooseTuply _ | SetSt _ | SetStTuply _ | SetOf _
    | SetOfTuply _ | Product _ | Tuple _ | Fcn _ | FcnTuply _ | FcnApp _
    | Arrow _ | Rect _ | Record _ | Except _ | Dot _ | String _ | Num _
    | At _ -> unsupported "expression"

and holds i env e w = eval i env e w = Bool true

and step_to w t = step (current w) t

and elements = function
    | Set vs -> vs
    | Bool _ | Num _ -> unsupported "an element of something not a set"

(* `UNCHANGED e`, also for a tuple *)
and unchanged i env e w =
    match e.core with
    | Tuple es -> List.for_all (fun e -> unchanged i env e w) es
    | _ -> eval i env e w = eval i env e (next w)

and builtin i env b args w : value =
    let truth e = holds i env e w in
    let always p = List.for_all p (suffixes w) in
    let eventually p = List.exists p (suffixes w) in
    match b, args with
    | B.TRUE, [] -> Bool true
    | B.FALSE, [] -> Bool false
    | B.BOOLEAN, [] -> set [Bool false; Bool true]
    | B.Conj, [a; b] -> Bool (truth a && truth b)
    | B.Disj, [a; b] -> Bool (truth a || truth b)
    | B.Implies, [a; b] -> Bool (not (truth a) || truth b)
    | B.Equiv, [a; b] -> Bool (truth a = truth b)
    | B.Neg, [a] -> Bool (not (truth a))
    | B.Eq, [a; b] -> Bool (eval i env a w = eval i env b w)
    | B.Neq, [a; b] -> Bool (eval i env a w <> eval i env b w)
    | B.Mem, [a; s] ->
        Bool (List.mem (eval i env a w) (elements (eval i env s w)))
    | B.Notmem, [a; s] ->
        Bool (not (List.mem (eval i env a w) (elements (eval i env s w))))
    | (B.Prime | B.StrongPrime), [a] -> eval i env a (next w)
    | B.UNCHANGED, [a] -> Bool (unchanged i env a w)
    | B.ENABLED, [a] ->
        Bool (List.exists (fun t -> holds i env a (step_to w t))
            (states_like w))
    | B.Cdot, [a; b] ->
        let last = current (next w) in
        Bool (List.exists (fun t ->
            holds i env a (step_to w t) && holds i env b (step t last))
            (states_like w))
    | B.Box _, [a] -> Bool (always (holds i env a))
    | B.Diamond, [a] -> Bool (eventually (holds i env a))
    | B.Leadsto, [a; b] ->
        Bool (always (fun w -> not (holds i env a w)
            || List.exists (holds i env b) (suffixes w)))
    | B.Unprimable, [a] -> eval i env a w
    | _ -> unsupported ("builtin " ^ B.builtin_to_string b)

and meaning i env e : meaning =
    match e.core with
    | Ix n ->
        begin match List.nth_opt env (n - 1) with
        | Some m -> m
        | None -> unsupported "unbound index"
        end
    | Opaque s when Expr.Wrapper.is_name s ->
        Meaning (fun _ -> unsupported "wrapper without LAMBDA")
    | Opaque s -> i.symbol s
    | Internal b ->
        (* The operator applied to identifiers that mean the arguments *)
        Meaning (fun args w ->
            let ixs = List.mapi (fun k _ -> noprops (Ix (k + 1))) args in
            builtin i args b ixs w)
    | Lambda (vs, body) ->
        Meaning (fun args w ->
            if List.length args <> List.length vs then
                unsupported "number of arguments";
            eval i (List.rev_append args env) body w)
    | Parens (e, _) -> meaning i env e
    | _ -> Meaning (fun args w ->
            if args <> [] then unsupported "application of an expression";
            eval i env e w)

(* The meaning given in `Expr.Wrapper`: `\E v:  ENABLED B` and
`\E v:  A \cdot B`. *)
and wrapper_holds i env (wrapper: Expr.Wrapper.t) w =
    List.exists (fun values ->
        let env = List.rev_append (List.map constant values) env in
        match Expr.Wrapper.cdot_parts wrapper.body with
        | Some (a, b) when not wrapper.enabled ->
            enabled_or_cdot B.Cdot i env [a; b] w
        | _ -> enabled_or_cdot B.ENABLED i env [wrapper.body] w)
        (tuples (List.length wrapper.params) universe)

and enabled_or_cdot b i env args w = builtin i env b args w = Bool true

and define i env d : meaning =
    match d.core with
    | Operator (_, e) | Bpragma (_, e, _) -> meaning i env e
    | Recursive _ | Instance _ -> unsupported "definition"

(* The environments for the values of bound constants. *)
and bounds i env bs w : environment list =
    let rec go envs = function
        | [] -> envs
        | (_, _, dom) :: bs ->
            let values = match dom with
                | No_domain -> universe
                | Domain d -> elements (eval i env d w)
                | Ditto -> unsupported "Ditto" in
            go (List.concat_map (fun env ->
                List.map (fun v -> constant v :: env) values) envs) bs in
    go [env] bs

(* A sequent within a formula. *)
and sequent i env sq w =
    let rec go i env w hs = match Deque.front hs with
        | None -> holds i env sq.active w
        | Some (h, hs) ->
            match h.core with
            | Fact (e, Visible, time) ->
                let fact = match time with
                    | Always -> List.for_all (holds i env e) (suffixes w)
                    | Now | NotSet -> holds i env e w in
                not fact || go i (unused :: env) w hs
            | Fact (_, Hidden, _) ->
                (* the assumption cannot be used, but it is one *)
                unsupported "hidden assumption"
            | Defn (d, _, _, _) -> go i (define i env d :: env) w hs
            | Fresh (nm, _, _, _) | Flex nm when i.propositional ->
                (* the PTL back-end uses the name of the declaration only *)
                go i (i.symbol nm.core :: env) w hs
            | Fresh (_, Shape_expr, Constant, dom) ->
                let values = match dom with
                    | Unbounded -> universe
                    | Bounded (d, _) -> elements (eval i env d w) in
                List.for_all (fun v -> go i (constant v :: env) w hs) values
            | Fresh (nm, Shape_expr, (State | Action), Unbounded)
                    when i.rigid_variables ->
                List.for_all (fun v ->
                    List.for_all (fun v' ->
                        go (with_prime i nm.core v') (constant v :: env) w hs)
                        universe) universe
            | Flex nm when i.rigid_variables ->
                List.for_all (fun v ->
                    List.for_all (fun v' ->
                        go (with_prime i nm.core v') (constant v :: env) w hs)
                        universe) universe
            | Flex _ ->
                (* the values of the variable along the behavior *)
                let k = List.length (current w) in
                let w = unroll w in
                List.for_all (fun values ->
                    let states = Array.mapi (fun j s ->
                        s @ [List.nth values j]) w.states in
                    go i (variable k :: env) {w with states} hs)
                    (tuples (Array.length w.states) universe)
            | Fresh _ | FreshTuply _ -> unsupported "declaration" in
    go i env w sq.context

and with_prime i name v' =
    let s' = Frontend.Primed.symbol name in
    { i with symbol = fun s -> if s = s' then constant v' else i.symbol s }

and unused = Meaning (fun _ -> unsupported "a fact is not an identifier")


let obligation_value i declarations sq w =
    let rec go env declarations hs = match Deque.front hs with
        | None -> eval i env sq.active w
        | Some (h, hs) ->
            let assuming fact rest = if fact then rest () else Bool true in
            match h.core, declarations with
            | Fact (e, Visible, time), _ ->
                assuming (match time with
                    | Always -> List.for_all (holds i env e) (suffixes w)
                    | Now | NotSet -> holds i env e w)
                    (fun () -> go (unused :: env) declarations hs)
            | Fact (_, Hidden, _), _ -> go (unused :: env) declarations hs
            | Defn (d, _, _, _), _ ->
                go (define i env d :: env) declarations hs
            | Fresh (_, _, _, Bounded (d, _)), (Meaning f as m) :: declarations ->
                assuming (List.mem (f [] w) (elements (eval i env d w)))
                    (fun () -> go (m :: env) declarations hs)
            | (Fresh (_, _, _, Unbounded) | Flex _), m :: declarations ->
                go (m :: env) declarations hs
            | (Fresh _ | Flex _), [] -> unsupported "not declared"
            | FreshTuply _, _ -> unsupported "declaration" in
    go [] declarations sq.context

let obligation_holds i declarations sq w =
    obligation_value i declarations sq w = Bool true
