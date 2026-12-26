(* Property-based tests of the translations of proof obligations.

A random obligation is evaluated in a random finite model, and so is what the
proof manager makes of it. The properties say that a translation does not
make an obligation valid that is not: if the obligation is false in the
model, then some interpretation of the symbols makes the translated one false.

usage: property_test.exe [number of cases] [seed] [name of a property] *)
open Tlapm_lib
module Deque = Util.Deque
open Property
open Expr.T
open Semantics
open Generate

module B = Builtin


let hint s: Util.hint = noprops s
let choose st xs = List.nth xs (Random.State.int st (List.length xs))


(****************************************************************************)
(* Random obligations and models                                            *)
(****************************************************************************)

type case = {
    sq : sequent ;
    declarations : meaning list ;
    point : world ;
    choice : value list -> value ;
}

(* The declarations of all obligations. The operators that are not constant
come first, because the variables after them are independent of them. *)
let declared ~parameters = (if not parameters then [] else [
    (Fresh (hint "P", Shape_expr, State, Unbounded), variable);
    (Fresh (hint "A", Shape_op 1, Action, Unbounded),
        { level = 2 ; arity = 1 ; first_order = false ; max_argument = 1 });
    ]) @ [
    (Flex (hint "x"), variable);
    (Flex (hint "y"), variable);
    (Fresh (hint "c", Shape_expr, Constant, Unbounded), constant);
    (Fresh (hint "d", Shape_expr, Constant, Unbounded), constant);
    (Fresh (hint "G", Shape_op 1, Constant, Unbounded),
        { constant with arity = 1 ; max_argument = 2 });
    ]

let random_choice st =
    let seed = Random.State.bits st in
    fun values ->
        let k = Hashtbl.hash (seed, values) in
        match values with
        | [] -> List.nth universe (k mod List.length universe)
        | _ -> List.nth values (k mod List.length values)

let random_value st = choose st universe

let random_model ~parameters st =
    let n = 1 + Random.State.int st 3 in
    let states = Array.init n (fun _ -> [random_value st; random_value st]) in
    let point = world states (Random.State.int st n) 0 in
    let table = List.map (fun v -> (v, random_value st)) universe in
    let c = Semantics.constant (random_value st) in
    let d = Semantics.constant (random_value st) in
    let g = Meaning (fun args w -> match args with
        | [Meaning f] ->
            begin match List.assoc_opt (f [] w) table with
            | Some v -> v
            | None -> Bool false  (* a set *)
            end
        | _ -> raise (Unsupported "arguments of G")) in
    let e = Semantics.constant (random_value st) in
    (* the operators that are not constant: any functions of what they can
    depend on *)
    let seed = Random.State.bits st in
    let any x = List.nth universe
        (Hashtbl.hash (seed, x) mod List.length universe) in
    let state w = match current w with
        | x :: y :: _ -> (x, y)
        | _ -> assert false in
    let p = Meaning (fun _ w -> any (state w, state w, [])) in
    let a = Meaning (fun args w ->
        let values = List.concat_map (fun (Meaning f) ->
            [f [] w; f [] (next w)]) args in
        any (state w, state (next w), values)) in
    ((if parameters then [p; a] else [])
        @ [Semantics.variable 0; Semantics.variable 1; c; d; g; e], point)

(* An assumption that is a sequent *)
let random_sequent st scope ~level ~depth =
    let (h, id) = choose st [
        (Flex (hint "v"), variable);
        (Fresh (hint "k", Shape_expr, Constant, Unbounded), constant);
        ] in
    let scope = Some id :: scope in
    let facts = Random.State.int st 2 in
    let (hs, scope) =
        if facts = 0 then ([], scope)
        else
            ([noprops (Fact (Generate.expr st scope ~level ~depth, Visible, Now))],
             None :: scope) in
    noprops (Sequent {
        context = Deque.of_list (noprops h :: hs) ;
        active = Generate.expr st scope ~level ~depth })

(* An instance of an axiom about ENABLED, except for its conditions *)
let random_axiom st scope ~depth =
    let expr ?(scope=scope) level = Generate.expr st scope ~level ~depth in
    let apply b args = noprops (Apply (noprops (Internal b), args)) in
    let enabled a = apply B.ENABLED [a] in
    let a = expr 2 and b = expr (1 + Random.State.int st 2) in
    let (e, f) = match Random.State.int st 4 with
        | 0 -> (enabled (apply B.Disj [a; b]),
                apply B.Disj [enabled a; enabled b])
        | 1 -> (enabled (apply B.Conj [a; b]),
                apply B.Conj [enabled a; enabled b])
        | 2 -> (enabled (apply B.Conj [a; b]),
                apply B.Conj [b; enabled a])
        | _ ->
            let bounds = [(hint "i", Constant,
                Domain (noprops (SetEnum [b; expr 0])))] in
            let a = expr ~scope:(Some constant :: scope) 2 in
            (enabled (noprops (Quant (Exists, bounds, a))),
             noprops (Quant (Exists, bounds, enabled a))) in
    apply B.Equiv (if Random.State.bool st then [e; f] else [f; e])

let random_obligation
        ?(axiom=false) st ~parameters ~level ~depth ~definitions ~sequents ~visibility =
    let scope = List.rev_map (fun (_, id) -> Some id) (declared ~parameters) in
    let hyps = List.map (fun (h, _) -> noprops h)
        (declared ~parameters) in
    let rec define k (scope, hyps) =
        if k = 0 then (scope, hyps)
        else begin
            let name = Printf.sprintf "D%d" k in
            let e = Generate.body st scope ~level:(min level 2) ~depth in
            let d = noprops (Operator (hint name, e)) in
            define (k - 1) (
                Some (definition scope e) :: scope,
                hyps @ [noprops (Defn (d, User, visibility, Export))])
        end in
    let (scope, hyps) = define (Random.State.int st (definitions + 1))
        (scope, hyps) in
    (* `NEW e \in {a, b}` *)
    let (scope, hyps) =
        if Random.State.int st 3 > 0 then (scope, hyps)
        else begin
            let element () = Generate.expr st scope ~level:(min level 2) ~depth:1 in
            let dom = noprops (SetEnum [element (); element ()]) in
            (Some constant :: scope,
             hyps @ [noprops (Fresh (hint "e", Shape_expr, Constant,
                Bounded (dom, Visible)))])
        end in
    let apply b args = noprops (Apply (noprops (Internal b), args)) in
    let identifiers = List.concat (List.mapi (fun k id -> match id with
        | Some id when id.arity = 0 && id.level <= 1 -> [k + 1]
        | _ -> []) scope) in
    (* An equation between two expressions that occur in the goal, at the same
    places: what a translation may wrongly replace by equals. *)
    let small () = match Random.State.int st 3 with
        | 0 -> Generate.expr st scope ~level:(min level 1) ~depth:1
        | _ -> noprops (Ix (choose st identifiers)) in
    let (a, b) = (small (), small ()) in
    let equation () =
        let e = match Random.State.int st 6 with
            | 0 -> apply B.Equiv [a; b]
            | 1 -> apply B.Conj [apply B.Eq [a; b];
                Generate.expr st scope ~level ~depth:1]
            | _ -> apply B.Eq [a; b] in
        if level >= 2 && Random.State.int st 6 = 0 then apply B.Prime [e]
        else e in
    let facts = List.init (Random.State.int st 3) (fun k ->
        let e = match Random.State.int st 4 with
            | 0 when sequents -> random_sequent st scope ~level ~depth:(depth - 1)
            | 1 -> Generate.expr st scope ~level ~depth:(depth - 1)
            | _ -> equation () in
        let time = if Random.State.int st 3 = 0 then Always else Now in
        noprops (Fact (Expr.Subst.app_expr (Expr.Subst.shift k) e,
            Visible, time))) in
    let value = min level 2 in
    let goal =
        if axiom then random_axiom st scope ~depth:(depth - 1) else
        let operators = List.concat (List.mapi (fun k id -> match id with
            | Some id when id.arity = 1 && not id.first_order -> [k + 1]
            | _ -> []) scope) in
        match Random.State.int st 6 with
        | 0 -> Generate.expr st scope ~level ~depth
        | 1 ->
            (* D(a) = D(b) *)
            let d = noprops (Ix (choose st operators)) in
            let instance a = noprops (Apply (d, [a])) in
            apply B.Eq [instance a; instance b]
        | 2 ->
            (* Op(F) = Op(H) for two operators *)
            let operator () = Generate.operator st scope ~level:value ~depth:1 in
            let id = { constant with arity = 1 ; max_argument = 1 } in
            let p = Generate.expr st (Some id :: scope) ~level:value ~depth in
            let instance f = Expr.Subst.app_expr
                (Expr.Subst.scons f (Expr.Subst.shift 0)) p in
            apply B.Eq [instance (operator ()); instance (operator ())]
        | _ ->
            (* P(a) = P(b), or P(a) <=> P(b) *)
            let p = Generate.expr st (Some constant :: scope)
                ~level:value ~depth in
            let instance a = Expr.Subst.app_expr
                (Expr.Subst.scons a (Expr.Subst.shift 0)) p in
            let op = if Random.State.bool st then B.Eq else B.Equiv in
            apply op [instance a; instance b] in
    let goal = Expr.Subst.app_expr (Expr.Subst.shift (List.length facts)) goal in
    let hyps = hyps @ facts in
    { context = Deque.of_list hyps ; active = goal }

let no_symbols s = raise (Unsupported ("symbol " ^ s))

let intended case = {
    choose = case.choice ; symbol = no_symbols ;
    propositional = false ; rigid_variables = false }

let random_case ?axiom ?(parameters=false) st
        ~level ~depth ~definitions ~sequents ~visibility =
    let sq = random_obligation ?axiom st ~parameters
        ~level ~depth ~definitions ~sequents ~visibility in
    let model () =
        let (declarations, point) = random_model ~parameters st in
        { sq ; declarations ; point ; choice = random_choice st } in
    (* preferably a model in which the obligation is false *)
    let rec search k =
        let case = model () in
        if k = 0 then case
        else match obligation_holds (intended case) case.declarations sq
            case.point with
        | false -> case
        | true -> search (k - 1)
        | exception Unsupported _ -> case in
    search 12


(****************************************************************************)
(* Interpretations of symbols                                               *)
(****************************************************************************)

type key = string * int * value list

exception Need of key
exception Too_many

(* Whether `test symbol` is false for some interpretation of the symbols, by
the values in `values`. A symbol is a function of its arguments and, if
`varying`, of the point. *)
let refutable ~varying ~values ~(point: world -> int) test =
    let table: (key, value) Hashtbl.t = Hashtbl.create 16 in
    let nodes = ref 0 in
    let symbol s = Meaning (fun args w ->
        let args = List.map (fun (Meaning f) -> f [] w) args in
        let key = (s, (if varying then point w else 0), args) in
        match Hashtbl.find_opt table key with
        | Some v -> v
        | None -> raise (Need key)) in
    let rec search () =
        incr nodes;
        if !nodes > 5000 then raise Too_many;
        match test symbol with
        | result -> not result
        | exception Need key ->
            List.exists (fun v ->
                Hashtbl.replace table key v;
                let found = search () in
                Hashtbl.remove table key;
                found) values in
    search ()


(* A translated obligation: its declarations and definitions are symbols. *)
let translated_holds i sq w =
    let env = Deque.fold_left (fun env h -> (match h.core with
        | Fact _ -> Meaning (fun _ _ -> raise (Unsupported "fact"))
        | _ -> i.symbol (hyp_name h)) :: env) [] sq.context in
    let (_, facts) = Deque.fold_left (fun (k, facts) h -> match h.core with
        | Fact (e, Visible, _) -> (k + 1, (k, e) :: facts)
        | _ -> (k + 1, facts)) (0, []) sq.context in
    let env_of k =
        List.filteri (fun j _ -> j >= List.length env - k) env in
    not (List.for_all (fun (k, e) -> holds i (env_of k) e w) (List.rev facts))
    || holds i env sq.active w


(****************************************************************************)
(* Properties                                                               *)
(****************************************************************************)

type result = Ok | Vacuous | Wrong of string

let show_sequent sq =
    Format.asprintf "%t" (fun ff ->
        ignore (Expr.Fmt.pp_print_sequent (Deque.empty, Ctx.dot) ff sq))

let translate f sq =
    let ob = {
        Proof.T.id = Some 1 ; obl = noprops sq ; fingerprint = None ;
        kind = Ob_main } in
    (f ob).Proof.T.obl.core

let first_order st =
    let case = random_case ~parameters:(Random.State.bool st) st
        ~level:(2 + Random.State.int st 2) ~depth:3 ~definitions:2 ~sequents:true ~visibility:Hidden in
    (case, fun () ->
        if obligation_holds (intended case) case.declarations case.sq case.point
        then Vacuous
        else begin
            let sq = translate Frontend.Action.process_obligation case.sq in
            let w = world [| [] |] 0 0 in
            if refutable ~varying:false ~values:universe ~point:(fun _ -> 0)
                (fun symbol -> translated_holds
                    { choose = case.choice ; symbol ; propositional = false ;
                      rigid_variables = true } sq w)
            then Ok
            else Wrong (show_sequent sq)
        end)

let temporal st =
    let case = random_case ~parameters:(Random.State.bool st) st
        ~level:3 ~depth:3 ~definitions:1 ~sequents:true ~visibility:Hidden in
    (case, fun () ->
        if obligation_holds (intended case) case.declarations case.sq case.point
        then Vacuous
        else begin
            let sq = translate Frontend.Pltl.process_obligation case.sq in
            if refutable ~varying:true ~values:[Bool false; Bool true]
                ~point:index
                (fun symbol -> translated_holds
                    { choose = case.choice ; symbol ; propositional = true ;
                      rigid_variables = false } sq case.point)
            then Ok
            else Wrong (show_sequent sq)
        end)

(* The value of the goal does not change. *)
let same_value ?axiom rewrite st =
    let case = random_case ?axiom st
        ~level:2 ~depth:3 ~definitions:2 ~sequents:false ~visibility:Hidden in
    (case, fun () ->
        let cx = Deque.empty in
        let e = Expr.Levels.compute_level cx (noprops (Sequent case.sq)) in
        let sq = match (rewrite cx e).core with
            | Sequent sq -> sq
            | _ -> assert false in
        let value sq = obligation_value (intended case) case.declarations
            sq case.point in
        let before = value case.sq in
        let after = value sq in
        if before = after then Ok
        else Wrong (Printf.sprintf "%s\nvalue before: %s, after: %s"
            (show_sequent sq) (show_value before) (show_value after)))

let expand cx e =
    Expr.Action.expand_action_operators cx e
        ~expand_enabled:true ~expand_cdot:true ~autouse:true
        ~used_identifiers:(Expr.Visit.collect_identifiers cx e)

let lambdify cx e =
    Expr.Action.lambdify cx e
        ~lambdify_enabled:true ~lambdify_cdot:true ~autouse:true
        ~used_identifiers:(Expr.Visit.collect_identifiers cx e)

let properties = [
    ("first-order translation", first_order);
    ("temporal translation", temporal);
    ("normalization", same_value Expr.Elab.normalize);
    ("expansion of ENABLED and \\cdot", same_value expand);
    ("binding of ENABLED and \\cdot", same_value lambdify);
    ("ENABLEDrewrites", same_value Expr.Enabled_rules.rewrites);
    ("ENABLEDrewrites, conjunctions",
        same_value ~axiom:true Expr.Enabled_rules.rewrites);
    ("ENABLEDaxioms", same_value ~axiom:true Expr.Enabled_rules.axioms);
    ]


(****************************************************************************)

let run name property ~count ~seed =
    let ok = ref 0 and vacuous = ref 0 and skipped = ref 0 and wrong = ref 0 in
    let reasons = Hashtbl.create 16 in
    let skip msg =
        incr skipped;
        Hashtbl.replace reasons msg
            (1 + Option.value ~default:0 (Hashtbl.find_opt reasons msg)) in
    for k = 1 to count do
        let st = Random.State.make [| seed; k |] in
        let (case, test) = property st in
        match (match test () with
            | result -> result
            | exception ((Assert_failure _ | Not_found | Invalid_argument _
                    | Match_failure _ | Util.Bug) as exn) ->
                Wrong ("exception " ^ Printexc.to_string exn)) with
        | Ok -> incr ok
        | Vacuous -> incr vacuous
        | Wrong after ->
            incr wrong;
            if !wrong <= 3 then
                Printf.printf
                    "\nWRONG %s, seed %d case %d\n%s\n---- becomes ----\n%s\n\
                     states: %s\n%!"
                    name seed k (show_sequent case.sq) after
                    (String.concat " " (List.map (fun w ->
                        "<<" ^ String.concat ", "
                            (List.map show_value (current w)) ^ ">>")
                        (suffixes case.point)))
        | exception Unsupported msg -> skip ("not evaluated: " ^ msg)
        | exception Too_many -> skip "too many interpretations"
        | exception Failure msg ->
            skip ("refused: " ^ String.sub msg 0 (min 60 (String.length msg)))
    done;
    Printf.printf "%-34s ok %d, vacuous %d, skipped %d, WRONG %d\n%!"
        name !ok !vacuous !skipped !wrong;
    if Sys.getenv_opt "VERBOSE" <> None then
        Hashtbl.iter (fun msg n -> Printf.printf "   %5d %s\n" n msg) reasons;
    !wrong = 0

let () =
    let arg k default = if Array.length Sys.argv > k then Sys.argv.(k)
        else default in
    let count = int_of_string (arg 1 "300") in
    let seed = int_of_string (arg 2 "1") in
    let only = arg 3 "" in
    let results = List.map (fun (name, property) ->
        only <> "" && only <> name || run name property ~count ~seed)
        properties in
    if not (List.for_all Fun.id results) then exit 1
