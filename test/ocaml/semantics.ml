(* Evaluation of TLA+ expressions in finite models. See the interface. *)
open Tlapm_lib
module Deque = Util.Deque
open Property
open Expr.T

module B = Builtin


type value =
    | Bool of bool | Num of int | Str of string | Set of value list
    | Function of (value * value) list

let rec show_value = function
    | Bool true -> "TRUE"
    | Bool false -> "FALSE"
    | Num n -> string_of_int n
    | Str s -> Printf.sprintf "%S" s
    | Set vs -> "{" ^ String.concat ", " (List.map show_value vs) ^ "}"
    | Function f ->
        "(" ^ String.concat " @@ " (List.map (fun (x, y) ->
            show_value x ^ " :> " ^ show_value y) f) ^ ")"

let universe = [Bool false; Bool true; Num 0]

let set vs = Set (List.sort_uniq compare vs)

(* The first value for an argument counts. *)
let func f =
    let add g (x, y) = if List.mem_assoc x g then g else (x, y) :: g in
    Function (List.sort compare (List.fold_left add [] f))

let tuple vs = func (List.mapi (fun k v -> (Num (k + 1), v)) vs)
let record fs = func (List.map (fun (l, v) -> (Str l, v)) fs)


type state = value list
type world = { states : state array ; loop : int ; i : int }

let world states loop i = { states ; loop ; i }

let current w = w.states.(w.i)
let states w = w.states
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
    unspecified : (string -> value list -> value) option ;
    variants : world -> world list ;
    hidden : bool ;
    choose : value list -> value ;
    symbol : string -> meaning ;
    propositional : bool ;
    rigid_variables : bool ;
}

let interpretation = {
    unspecified = None ;
    variants = (fun _ -> unsupported "temporal quantifier") ;
    hidden = false ;
    choose = (fun _ -> unsupported "CHOOSE") ;
    symbol = (fun _ -> unsupported "unknown identifier") ;
    propositional = false ;
    rigid_variables = false ;
}

type environment = meaning list

let unspecified i name args = match i.unspecified with
    | Some f -> f name args
    | None -> unsupported ("value of " ^ name)

(* The elements of a value that is not a set are not specified. *)
let elements i = function
    | Set vs -> vs
    | v when i.unspecified = None ->
        ignore v; unsupported "an element of something not a set"
    | v -> List.filter (fun x ->
        unspecified i "is an element of" [x; v] = Bool true) universe

let member i x s = match s with
    | Set vs -> List.mem x vs
    | _ -> List.mem x (elements i s)

let apply i f x = match f with
    | Function g when List.mem_assoc x g -> List.assoc x g
    | _ -> unspecified i "application" [f; x]

let rec update i f path v = match path, f with
    | [], _ -> v
    | x :: path, Function g when List.mem_assoc x g ->
        Function (List.map (fun (y, z) ->
            (y, if y = x then update i z path v else z)) g)
    | _, _ -> unspecified i "EXCEPT" (f :: v :: path)

let operator i b args = match b, args with
    | B.TRUE, [] -> Bool true
    | B.FALSE, [] -> Bool false
    | B.BOOLEAN, [] -> set [Bool false; Bool true]
    | B.Equiv, [a; b] -> Bool ((a = Bool true) = (b = Bool true))
    | B.Mem, [a; s] -> Bool (member i a s)
    | B.Notmem, [a; s] -> Bool (not (member i a s))
    | B.Plus, [Num a; Num b] -> Num (a + b)
    | B.Minus, [Num a; Num b] -> Num (a - b)
    | B.Setminus, [Set a; Set b] ->
        Set (List.filter (fun x -> not (List.mem x b)) a)
    | b, args -> unspecified i (B.builtin_to_string b) args

(* All lists of `n` elements of `xs`. *)
let rec tuples n xs =
    if n = 0 then [[]]
    else List.concat_map (fun t -> List.map (fun x -> x :: t) xs)
        (tuples (n - 1) xs)

(* The behaviors that differ from this one by a new variable *)
let extensions ?(values=universe) w =
    let w = unroll w in
    List.map (fun column ->
        { w with states = Array.mapi (fun j s ->
            s @ [List.nth column j]) w.states })
        (tuples (Array.length w.states) values)

(* The behaviors with the same steps, except that each state is repeated or
not, from this point on *)
let stuttering w =
    let n = Array.length w.states in
    let rec go k = if k = n then [[]] else
        List.concat_map (fun rest -> [(k, 1) :: rest; (k, 2) :: rest])
            (go (k + 1)) in
    List.map (fun repeated ->
        let position j = List.fold_left (fun p (k, r) ->
            if k < j then p + r else p) 0 repeated in
        { states = Array.of_list (List.concat_map (fun (k, r) ->
            List.init r (fun _ -> w.states.(k))) repeated) ;
          loop = position w.loop ; i = position w.i }) (go 0)


let states_like w = tuples (List.length (current w)) universe


let rec eval i env e w : value =
    let value e = eval i env e w in
    let truth e = holds i env e w in
    match Expr.Wrapper.of_expr e with
    | Some wrapper -> Bool (wrapper_holds i env wrapper w)
    | None ->
    match e.core with
    | Num (n, "") -> Num (int_of_string n)
    | Num (n, m) -> unspecified i (n ^ "." ^ m) []
    | String s -> Str s
    | Tuple es -> tuple (List.map value es)
    | Record fs -> record (List.map (fun (l, e) -> (l, value e)) fs)
    | Dot (f, l) -> apply i (value f) (Str l)
    | FcnApp (f, [e]) -> apply i (value f) (value e)
    | FcnApp (f, es) -> apply i (value f) (tuple (List.map value es))
    | Except (f, us) ->
        List.fold_left (fun f (path, e) ->
            let path = List.map (function
                | Except_dot l -> Str l
                | Except_apply e -> value e) path in
            update i f path (value e)) (value f) us
    | SetSt (_, dom, e) ->
        set (List.filter (fun v -> holds i (constant v :: env) e w)
            (elements i (value dom)))
    | SetOf (e, bs) ->
        set (List.map (fun env -> eval i env e w) (bounds i env bs w))
    | Fcn (bs, e) ->
        func (List.map (fun env' ->
            let argument k =
                let Meaning f = List.nth env' k in f [] w in
            let n = List.length bs in
            let arguments = List.init n (fun k -> argument (n - 1 - k)) in
            ((match arguments with [x] -> x | xs -> tuple xs),
             eval i env' e w)) (bounds i env bs w))
    | Product es -> unspecified i "\\X" (List.map value es)
    | Arrow (a, b) -> unspecified i "->" [value a; value b]
    | Rect fs ->
        (* the order of the fields does not matter *)
        let fs = List.sort compare (List.map (fun (l, e) -> (l, value e)) fs) in
        unspecified i ("[:] " ^ String.concat " " (List.map fst fs))
            (List.map snd fs)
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
            | Some dom -> elements i (value dom) in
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
    | Tquant (q, vs, e) ->
        let rec go env w = function
            | [] -> holds i env e w
            | _ :: vs ->
                let k = List.length (current w) in
                let body w = go (variable k :: env) w vs in
                match q with
                | Forall -> List.for_all body (i.variants w)
                | Exists -> List.exists body (i.variants w) in
        Bool (go env w vs)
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
    | Bang _ | QuantTuply _ | ChooseTuply _ | SetStTuply _
    | SetOfTuply _ | FcnTuply _ | At _ -> unsupported "expression"

and holds i env e w = eval i env e w = Bool true

and step_to w t = step (current w) t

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
        Bool (member i (eval i env a w) (eval i env s w))
    | B.Notmem, [a; s] ->
        Bool (not (member i (eval i env a w) (eval i env s w)))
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
    | (B.Cdot | B.Actplus | B.Irregular), _ ->
        unsupported ("builtin " ^ B.builtin_to_string b)
    | _ -> operator i b (List.map (fun e -> eval i env e w) args)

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
    let rec go previous envs = function
        | [] -> envs
        | (_, _, dom) :: bs ->
            let values = match dom with
                | No_domain -> universe
                | Domain d -> elements i (eval i env d w)
                | Ditto -> previous in
            go values (List.concat_map (fun env ->
                List.map (fun v -> constant v :: env) values) envs) bs in
    go [] [env] bs

(* A sequent within a formula. *)
and sequent i env sq w =
    let rec go i env w hs = match Deque.front hs with
        | None -> holds i env sq.active w
        | Some (h, hs) ->
            match h.core with
            | Fact (_, Hidden, _) when not i.hidden ->
                (* the assumption cannot be used, but it is one *)
                unsupported "hidden assumption"
            | Fact (e, _, time) ->
                let fact = match time with
                    | Always -> List.for_all (holds i env e) (suffixes w)
                    | Now | NotSet -> holds i env e w in
                not fact || go i (unused :: env) w hs
            | Defn (d, _, _, _) -> go i (define i env d :: env) w hs
            | Fresh (nm, _, _, _) | Flex nm when i.propositional ->
                (* the PTL back-end uses the name of the declaration only *)
                go i (i.symbol nm.core :: env) w hs
            | Fresh (_, Shape_expr, Constant, dom) ->
                let values = match dom with
                    | Unbounded -> universe
                    | Bounded (d, _) -> elements i (eval i env d w) in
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
                List.for_all (fun w -> go i (variable k :: env) w hs)
                    (extensions w)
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
                assuming (member i (f [] w) (eval i env d w))
                    (fun () -> go (m :: env) declarations hs)
            | (Fresh (_, _, _, Unbounded) | Flex _), m :: declarations ->
                go (m :: env) declarations hs
            | (Fresh _ | Flex _), [] -> unsupported "not declared"
            | FreshTuply _, _ -> unsupported "declaration" in
    go [] declarations sq.context

let obligation_holds i declarations sq w =
    obligation_value i declarations sq w = Bool true
