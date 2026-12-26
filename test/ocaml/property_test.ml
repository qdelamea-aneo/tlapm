(* Property-based tests of the translations of proof obligations.

A random obligation is evaluated in a random finite model, and so is what the
proof manager makes of it. The properties say that a translation does not
make an obligation valid that is not: if the obligation is false in the
model, then some interpretation of the symbols makes the translated one false.

usage: property_test.exe [number of cases] [seed] [names of properties]
The names are separated by `;`. With VERBOSE set, the reasons why cases are
skipped are printed. *)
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
stand for expressions that can be written where they are declared. So they
depend on the variable `z`, but not on `x` and `y`, which are declared later. *)
let declared ~parameters = (if not parameters then [] else [
    (Flex (hint "z"), variable);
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
    let n = 1 + Random.State.int st 2 in
    (* the values of x and y, and of z *)
    let width = if parameters then 3 else 2 in
    let states = Array.init n (fun _ ->
        List.init width (fun _ -> random_value st)) in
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
    let state w = List.nth (current w) 2 in
    let p = Meaning (fun _ w -> any (state w, state w, [])) in
    let a = Meaning (fun args w ->
        let values = List.concat_map (fun (Meaning f) ->
            [f [] w; f [] (next w)]) args in
        any (state w, state (next w), values)) in
    ((if parameters then [Semantics.variable 2; p; a] else [])
        @ [Semantics.variable 0; Semantics.variable 1; c; d; g; e], point)

(* An assumption that is a sequent, and what it says of its declaration: an
implication in which the declaration is the innermost identifier. The
declaration may have the name of another one. *)
let rec random_sequent st scope ~level ~depth =
    let outer = scope in
    let (h, id) =
        if Random.State.int st 3 > 0 then
            (Flex (hint (choose st ["v"; "x"; "y"])), variable)
        else
            (Fresh (hint (choose st ["k"; "c"; "d"]), Shape_expr, Constant,
                Unbounded), constant) in
    let scope = Some id :: scope in
    let conclusion =
        if level >= 1 && Random.State.int st 4 = 0 then begin
            (* `ENABLED (v' # y')`: the declaration is independent *)
            let prime n = noprops (Apply (noprops (Internal B.Prime),
                [noprops (Ix n)])) in
            let ids = List.concat (List.mapi (fun k id -> match id with
                | Some id when id.arity = 0 && id.level <= 1 -> [k + 2]
                | _ -> []) outer) in
            noprops (Apply (noprops (Internal B.ENABLED),
                [noprops (Apply (noprops (Internal B.Neq),
                    [prime 1; prime (choose st ids)]))]))
        end else
            Generate.expr st scope ~level ~depth in
    let shift = Expr.Subst.app_expr (Expr.Subst.shift 1) in
    let sequent hs e = noprops (Sequent {
        context = Deque.of_list (noprops h :: hs) ; active = e }) in
    if Random.State.bool st then
        (sequent [] conclusion, conclusion)
    else begin
        let assumption =
            if depth > 1 && Random.State.int st 3 = 0 then
                fst (random_sequent st scope ~level ~depth:1)
            else Generate.expr st scope ~level ~depth in
        let fact = noprops (Fact (assumption, Visible, Now)) in
        (sequent [fact] (shift conclusion),
         noprops (Apply (noprops (Internal B.Implies),
            [assumption; conclusion])))
    end

(* An instance of an axiom about ENABLED, except for its conditions *)
let random_axiom st scope ~depth =
    let expr ?(scope=scope) level = Generate.expr st scope ~level ~depth in
    let apply b args = noprops (Apply (noprops (Internal b), args)) in
    let enabled a = apply B.ENABLED [a] in
    let a = expr 2 and b = expr (1 + Random.State.int st 2) in
    let (e, f) = match Random.State.int st 5 with
        | 0 -> (enabled (apply B.Disj [a; b]),
                apply B.Disj [enabled a; enabled b])
        | 1 -> (enabled (apply B.Conj [a; b]),
                apply B.Conj [enabled a; enabled b])
        | 2 -> (enabled (apply B.Conj [a; b]),
                apply B.Conj [b; enabled a])
        | 3 ->
            (* x' = A *)
            let x = noprops (Ix (choose st (List.concat (List.mapi
                (fun k id -> if id = Some variable then [k + 1] else [])
                scope)))) in
            (enabled (apply B.Eq [apply B.Prime [x]; a]), expr 1)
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
    (* Different declarations can have the same name. *)
    let same_names = Random.State.int st 4 = 0 in
    let name nm = if same_names then "x" else nm in
    let hyps = List.map (fun (h, _) -> noprops (match h with
        | Flex nm -> Flex (hint (name nm.core))
        | Fresh (nm, shp, k, dom) -> Fresh (hint (name nm.core), shp, k, dom)
        | h -> h)) (declared ~parameters) in
    let rec define k (scope, hyps) =
        if k = 0 then (scope, hyps)
        else begin
            let name = name (Printf.sprintf "D%d" k) in
            let e = Generate.body st scope ~level:(min level 2) ~depth in
            let d = noprops (Operator (hint name, e)) in
            define (k - 1) (
                Some (definition scope e) :: scope,
                hyps @ [noprops (Defn (d, User, visibility, Export))])
        end in
    let (scope, hyps) = define (Random.State.int st (definitions + 1))
        (scope, hyps) in
    (* `NEW e \in {a, b}` *)
    let (scope, hyps, domain) =
        if Random.State.int st 3 > 0 then (scope, hyps, None)
        else begin
            let element () = Generate.expr st scope ~level:(min level 2) ~depth:1 in
            let dom = noprops (SetEnum [element (); element ()]) in
            (Some constant :: scope,
             hyps @ [noprops (Fresh (hint (name "e"), Shape_expr, Constant,
                Bounded (dom, Visible)))],
             Some (Expr.Subst.app_expr (Expr.Subst.shift 1) dom))
        end in
    let apply b args = noprops (Apply (noprops (Internal b), args)) in
    let value = min level 2 in
    let identifiers = List.concat (List.mapi (fun k id -> match id with
        | Some id when id.arity = 0 && id.level <= 1 -> [k + 1]
        | _ -> []) scope) in
    (* An equation between two expressions that occur in the goal, at the same
    places: what a translation may wrongly replace by equals. *)
    let small () = match Random.State.int st 3 with
        | 0 -> Generate.expr st scope ~level:(min level 1) ~depth:1
        | _ -> noprops (Ix (choose st identifiers)) in
    let (a, b) = (small (), small ()) in
    let primed = level >= 2 && Random.State.int st 5 = 0 in
    let equation () =
        let e = match Random.State.int st 6 with
            | 0 -> apply B.Equiv [a; b]
            | 1 -> apply B.Conj [apply B.Eq [a; b];
                Generate.expr st scope ~level ~depth:1]
            | _ -> apply B.Eq [a; b] in
        if primed then apply B.Prime [e] else e in
    (* two operators that are equal for all constants, perhaps *)
    let operator () = Generate.operator st scope ~level:value ~depth:1 in
    let (f, g) = (operator (), operator ()) in
    let equal_for_constants () =
        let shift = Expr.Subst.app_expr (Expr.Subst.shift 1) in
        let instance f = match (shift f).core with
            | Lambda (_, body) ->
                Expr.Subst.app_expr (Expr.Subst.scons (noprops (Ix 1))
                    (Expr.Subst.shift 0)) body
            | _ -> assert false in
        noprops (Quant (Forall, [(hint "b", Constant, No_domain)],
            apply B.Eq [instance f; instance g])) in
    let template = Random.State.int st 8 in
    let said = ref None in
    let facts = List.init (Random.State.int st 3) (fun k ->
        let e = match Random.State.int st 4 with
            | 0 when sequents ->
                let (e, implication) =
                    random_sequent st scope ~level ~depth:(depth - 1) in
                said := Some implication;
                e
            | 1 -> Generate.expr st scope ~level ~depth:(depth - 1)
            | _ when template = 2 -> equal_for_constants ()
            | _ -> equation () in
        let time = if Random.State.int st 3 = 0 then Always else Now in
        noprops (Fact (Expr.Subst.app_expr (Expr.Subst.shift k) e,
            Visible, time))) in
    let goal =
        if axiom then random_axiom st scope ~depth:(depth - 1) else
        let operators = List.concat (List.mapi (fun k id -> match id with
            | Some id when id.arity = 1 && not id.first_order -> [k + 1]
            | _ -> []) scope) in
        match template with
        | 0 when Random.State.bool st ->
            Generate.expr st scope ~level ~depth
        | 0 ->
            (* e' = e, which holds if `e` has the same value in all states *)
            let e = Generate.expr st scope ~level:1 ~depth:(depth - 1) in
            if level < 2 then apply B.Eq [e; e]
            else apply B.Eq [apply B.Prime [e]; e]
        | 1 ->
            (* D(a) = D(b) *)
            let n = choose st operators in
            let level = match List.nth scope (n - 1) with
                | Some id -> id.level
                | None -> 3 in
            let instance a =
                let e = noprops (Apply (noprops (Ix n), [a])) in
                if primed && level <= 1 then apply B.Prime [e] else e in
            apply B.Eq [instance a; instance b]
        | 2 ->
            (* Op(f) = Op(g) *)
            let seconds = List.concat (List.mapi (fun k id -> match id with
                | Some id when id.first_order -> [k + 1]
                | _ -> []) scope) in
            let id = { constant with arity = 1 ; max_argument = 1 } in
            let p = Generate.expr st (Some id :: scope) ~level:value ~depth in
            let t = small () in
            let instance f =
                if seconds <> [] then
                    noprops (Apply (noprops (Ix (List.hd seconds)), [f; t]))
                else
                    Expr.Subst.app_expr
                        (Expr.Subst.scons f (Expr.Subst.shift 0)) p in
            apply B.Eq [instance f; instance g]
        | 3 when !said <> None ->
            (* an instance of what a sequent says *)
            Expr.Subst.app_expr (Expr.Subst.scons (small ())
                (Expr.Subst.shift 0)) (Option.get !said)
        | 4 when level >= 3 && domain <> None ->
            apply (B.Box true)
                [apply B.Mem [noprops (Ix 1); Option.get domain]]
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
let same_value ?axiom ?(depth=3) rewrite st =
    let case = random_case ?axiom st
        ~level:2 ~depth ~definitions:2 ~sequents:false ~visibility:Hidden in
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

(* The definitions of an instantiated module.

A random module `Inner` is instantiated in a random module, by the parser and
the elaborator of tlapm. The definition `I!D` is applied to random arguments.
Its meaning is that of `D` in states that have the values of the substituted
expressions for the variables of `Inner`. The operators `ENABLED` and `\cdot`
of `D` bind the values of the variables of `Inner` in the other states, and
those of the outer variables in the arguments, independently (see
`Expr.Wrapper`). *)
let instance after st =
    (* An operator that is not Leibniz is applied to the substituted
    expressions, not to the variables of `Inner`: this is not what is
    computed here. *)
    let rec leibniz_operator st scope =
        let e = Generate.operator st scope ~level:1 ~depth:2 in
        if (Generate.definition scope e).max_argument = 2 then e
        else leibniz_operator st scope in
    let name = Printf.sprintf in
    let outer_scope = List.rev_map (fun (_, id) -> Some id)
        (declared ~parameters:false) in
    let outer_cx = Deque.of_list (List.map (fun (h, _) -> noprops h)
        (declared ~parameters:false)) in
    let inner_declared = [
        (Flex (hint "u"), variable);
        (Flex (hint "v"), variable);
        (Fresh (hint "k", Shape_expr, Constant, Unbounded), constant);
        (Fresh (hint "H", Shape_op 1, Constant, Unbounded),
            { constant with arity = 1 ; max_argument = 2 });
        ] in
    let inner_scope = List.rev_map (fun (_, id) -> Some id) inner_declared in
    let outer_names = ["G"; "d"; "c"; "y"; "x"] in
    (* the definitions of the inner module, and its text *)
    let rec define k scope names definitions text =
        if k > 2 then (scope, List.rev definitions, text)
        else begin
            let nm = name "D%d" k in
            let e = Generate.body st scope ~level:2 ~depth:3 in
            let (parameters, body) = Generate.definition_text names e in
            define (k + 1)
                (Some (Generate.definition scope e) :: scope)
                (nm :: names)
                (noprops (Operator (hint nm, e)) :: definitions)
                (text ^ name "%s%s == %s\n" nm parameters body)
        end in
    let (scope, definitions, text) =
        define 1 inner_scope ["H"; "k"; "v"; "u"] [] "" in
    let u = Generate.expr st outer_scope ~level:1 ~depth:2 in
    let v = Generate.expr st outer_scope ~level:1 ~depth:2 in
    let k = Generate.expr st outer_scope ~level:0 ~depth:2 in
    let h = noprops (Ix 1) in  (* G *)
    let content = name
        "---- MODULE Outer ----\nVARIABLES x, y\nCONSTANTS c, d, G(_)\n\
         ---- MODULE Inner ----\nVARIABLES u, v\nCONSTANTS k, H(_)\n%s====\n\
         I == INSTANCE Inner WITH u <- (%s), v <- (%s), k <- (%s), H <- G\n\
         ====\n" text
        (Generate.text outer_names u) (Generate.text outer_names v)
        (Generate.text outer_names k) in
    (* the application of the last definition *)
    let id = match scope with Some id :: _ -> id | _ -> assert false in
    let argument () = Generate.expr st outer_scope ~level:1 ~depth:2 in
    let arguments =
        if id.first_order then
            leibniz_operator st outer_scope :: [argument ()]
        else List.init id.arity (fun _ -> argument ()) in
    let (declarations, point) = random_model ~parameters:false st in
    let case = {
        sq = { context = outer_cx ; active = noprops (String content) } ;
        declarations ; point ; choice = random_choice st } in
    (case, fun () ->
        let i = intended case in
        (* the meanings of the outer declarations; `e` is not one here *)
        let outer = match List.rev case.declarations with
            | _ :: env -> env
            | [] -> assert false in
        let value e w = eval i outer e w in
        let combined = map_states (fun w ->
            current w @ [value u w; value v w]) point in
        let inner = [
            meaning i outer h;
            meaning i outer k;
            Semantics.variable 3;
            Semantics.variable 2 ] in
        let env = List.fold_left (fun env d -> Semantics.define i env d :: env)
            inner definitions in
        let Meaning d = List.hd env in
        let arguments_meaning = List.map (meaning i outer) arguments in
        let expected = d arguments_meaning combined in
        let m = match modctx_of_string ~content ~filename:"Outer.tla"
            ~loader_paths:[] ~prefer_stdlib:false with
            | Result.Ok (_, m) -> m
            | Error (_, msg) -> failwith ("parser: " ^ msg) in
        let cx = List.fold_left (fun cx mu ->
            Deque.append_list cx (Module.T.hyps_of_modunit mu))
            Deque.empty m.core.body in
        let find nm = match Deque.find ~backwards:true cx
            (fun h -> hyp_name h = nm) with
            | Some (n, _) -> n + 1
            | None -> failwith ("no definition " ^ nm) in
        (* everything is defined after the declarations of the outer module *)
        let shift = Expr.Subst.shift (Deque.size cx - 5) in
        let op = noprops (Ix (find "I!D2")) in
        let e = match arguments with
            | [] -> op
            | _ -> noprops (Apply (op,
                List.map (Expr.Subst.app_expr shift) arguments)) in
        let e = after cx e in
        let env = Deque.fold_left (fun env h -> match h.core with
            | Defn (d, _, _, _) -> Semantics.define i env d :: env
            | _ -> env) outer cx in
        let actual = eval i env e point in
        if actual = expected then Ok
        else Wrong (Printf.sprintf "%s\nvalue: %s, expected: %s"
            (Expr.Fmt.string_of_expr cx e)
            (show_value actual) (show_value expected)))

let unchanged _ e = e

(* Expand the definition, and normalize the wrappers in it. *)
let normalized cx e =
    let (n, args) = match e.core with
        | Ix n -> (n, [])
        | Apply ({core = Ix n}, args) -> (n, args)
        | _ -> assert false in
    let e = match (get_val_from_id cx n).core with
        | Defn ({core = Operator (_, body)}, _, _, _) ->
            let body = Expr.Subst.app_expr (Expr.Subst.shift n) body in
            if args = [] then body
            else noprops (Expr.Subst.normalize body args)
        | _ -> assert false in
    Expr.Wrapper_normal.normalize cx e

let expand cx e =
    Expr.Action.expand_action_operators cx e
        ~expand_enabled:true ~expand_cdot:true ~autouse:true
        ~used_identifiers:(Expr.Visit.collect_identifiers cx e)

let lambdify cx e =
    Expr.Action.lambdify cx e
        ~lambdify_enabled:true ~lambdify_cdot:true ~autouse:true
        ~used_identifiers:(Expr.Visit.collect_identifiers cx e)

(* What the proof manager computes about an expression, its level for
example, tells what the value of the expression depends on. The expression is
the goal of a random obligation; the value is computed at several points of
random behaviors, with the same values of the constants. *)
let analysis check st =
    let case = random_case st
        ~level:3 ~depth:3 ~definitions:2 ~sequents:false ~visibility:Hidden in
    (* the declarations and definitions, without the facts *)
    let e = match case.sq.active.core with
        | Apply (_, [a; _]) -> a
        | _ -> case.sq.active in
    let sq = { case.sq with active = e } in
    let case = { case with sq } in
    let points = List.concat (List.init 3 (fun _ ->
        let (_, point) = random_model ~parameters:false st in
        suffixes point)) in
    (case, fun () ->
        let sq = match (Expr.Levels.compute_level Deque.empty
            (noprops (Sequent sq))).core with
            | Sequent sq -> sq
            | _ -> assert false in
        let i = intended case in
        let (env, _) = Deque.fold_left (fun (env, declarations) h ->
            match h.core, declarations with
            | Fact _, _ ->
                (Meaning (fun _ _ -> raise (Unsupported "fact")) :: env,
                 declarations)
            | Defn (d, _, _, _), _ ->
                (Semantics.define i env d :: env, declarations)
            | _, m :: declarations -> (m :: env, declarations)
            | _, [] -> assert false) ([], case.declarations) sq.context in
        check sq.context sq.active env (fun w -> eval i env sq.active w) i points)

let pairs xs = List.concat_map (fun x -> List.map (fun y -> (x, y)) xs) xs

let same_values name related value points =
    match List.find_opt (fun (w, w') ->
        related w w' && value w <> value w') (pairs points) with
    | None -> Ok
    | Some (w, w') ->
        let show w = String.concat ", " (List.map show_value (current w)) in
        Wrong (Printf.sprintf "%s, but %s at <<%s>> and %s at <<%s>>" name
            (show_value (value w)) (show w) (show_value (value w')) (show w'))

let levels = analysis (fun cx e _ value _ points ->
    let level = Expr.Levels.level_of cx e in
    same_values (Printf.sprintf "level %d" level) (fun w w' ->
        match level with
        | 0 -> true
        | 1 -> current w = current w'
        | 2 -> current w = current w' && current (next w) = current (next w')
        | _ -> false) value points)

let rigid = analysis (fun cx e _ value _ points ->
    if Expr.Rigid.is_rigid Obligation cx e then
        same_values "rigid" (fun _ _ -> true) value points
    else Vacuous)

let state_level = analysis (fun cx e _ value _ points ->
    if Expr.Rigid.is_state_level cx e then
        same_values "state-level" (fun w w' -> current w = current w')
            value points
    else Vacuous)

let next_state = analysis (fun cx e _ value _ points ->
    if Expr.Rigid.is_next_state cx e then
        same_values "next state" (fun w w' ->
            current (next w) = current (next w')) value points
    else Vacuous)

(* A formula of the time `Always` holds always if it holds. *)
let time = analysis (fun cx e _ value _ points ->
    if Expr.Temporal_props.compute_time cx e <> Always then Vacuous
    else match List.find_opt (fun w -> value w = Bool true
        && List.exists (fun w -> value w <> Bool true) (suffixes w)) points with
        | None -> Ok
        | Some _ -> Wrong "it holds at a point and not at a later one")

(* A definition that is Leibniz in an argument has the same value for two
arguments that have the same value in the current state. *)
let leibniz st =
    let seed = Random.State.bits st in
    analysis (fun cx _ env _ _ points ->
        let any k w = List.nth universe
            (Hashtbl.hash (seed, k, current w, index w) mod List.length universe) in
        let argument k = Meaning (fun _ w -> any k w) in
        let agrees_at w k k' = Meaning (fun _ w' ->
            if current w' = current w then any k w' else any k' w') in
        let results = List.mapi (fun j (Meaning d) ->
            match (get_val_from_id cx (j + 1)).core with
            | Defn ({core = Operator (_, {core = Lambda ([_, Shape_expr], _)})},
                    _, _, _) when Expr.SubstOp.is_leibniz_arg cx (j + 1) 0 ->
                if List.for_all (fun w ->
                    d [argument 0] w = d [agrees_at w 0 1] w) points
                then Ok
                else Wrong (hyp_name (get_val_from_id cx (j + 1))
                    ^ " is not Leibniz")
            | _ -> Vacuous) env in
        match List.find_opt (function Wrong _ -> true | _ -> false) results with
        | Some wrong -> wrong
        | None -> if List.mem Ok results then Ok else Vacuous) st

(* Change one place of an expression: another identifier, another quantifier,
or the two arguments of a binary operator exchanged. *)
let edit st e =
    let places = ref 0 and target = ref (-1) in
    let hit () =
        incr places;
        !places = !target in
    let visitor = object
        inherit [unit] Expr.Visit.map as super
        method expr (((), cx) as scx) e =
            let size = Deque.size cx in
            match e.core with
            | Ix _ when size > 0 && hit () ->
                noprops (Ix (1 + Random.State.int st size))
            | Quant (q, bs, a) when hit () ->
                super#expr scx (noprops (
                    Quant ((if q = Forall then Exists else Forall), bs, a)))
            | Apply (op, [a; b]) when hit () ->
                super#expr scx (noprops (Apply (op, [b; a])))
            | _ -> super#expr scx e
    end in
    ignore (visitor#expr ((), Deque.empty) e);
    target := 1 + Random.State.int st (max 1 !places);
    places := 0;
    visitor#expr ((), Deque.empty) e

(* All values of the variables in two successive states, and of the
constants. *)
let all_models =
    List.map (function
        | [x; y; x'; y'; c; d; e] ->
            (List.map Semantics.constant [c; d; e],
             world [| [x; y]; [x'; y'] |] 1 0)
        | _ -> assert false) (tuples 7 universe)

(* Two obligations with the same fingerprint are both valid, or none is. *)
let fingerprints st =
    let case = random_case st
        ~level:2 ~depth:2 ~definitions:0 ~sequents:false ~visibility:Hidden in
    let e = noprops (Sequent case.sq) in
    (case, fun () ->
        let e' = edit st e in
        let sequent e =
            match (Expr.Levels.recompute_level Deque.empty e).core with
            | Sequent sq -> sq
            | _ -> assert false in
        let sq = sequent e and sq' = sequent e' in
        let fingerprint sq = Backend.Fingerprints.fingerprint {
            Proof.T.id = Some 1 ; obl = noprops sq ; fingerprint = None ;
            kind = Ob_main } in
        if fingerprint sq <> fingerprint sq' then Vacuous
        else begin
            let g = Meaning (fun _ _ -> raise (Unsupported "G")) in
            let valid sq =
                List.for_all (fun (constants, w) ->
                    match constants with
                    | [c; d; e] -> obligation_holds (intended case)
                        [Semantics.variable 0; Semantics.variable 1; c; d; g; e]
                        sq w
                    | _ -> assert false) all_models in
            if valid sq = valid sq' then Ok
            else Wrong ("same fingerprint, but not both are valid:\n"
                ^ show_sequent sq')
        end)

let properties = [
    ("fingerprints", fingerprints);
    ("levels", levels);
    ("rigid expressions", rigid);
    ("state-level expressions", state_level);
    ("next-state expressions", next_state);
    ("times", time);
    ("Leibniz operators", leibniz);
    ("first-order translation", first_order);
    ("temporal translation", temporal);
    ("normalization", same_value Expr.Elab.normalize);
    ("INSTANCE", instance unchanged);
    ("INSTANCE, normal form", instance normalized);
    ("INSTANCE, expansion", instance (fun cx e ->
        expand cx (normalized cx e)));
    ("expansion of ENABLED and \\cdot", same_value ~depth:4 expand);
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

(* The messages of tlapm about refused cases are not of interest. *)
let without_messages f =
    let null = Unix.openfile "/dev/null" [Unix.O_WRONLY] 0 in
    let stderr_ = Unix.dup Unix.stderr in
    Unix.dup2 null Unix.stderr;
    Fun.protect f ~finally:(fun () ->
        flush stderr;
        Unix.dup2 stderr_ Unix.stderr)

let () =
    let arg k default = if Array.length Sys.argv > k then Sys.argv.(k)
        else default in
    let count = int_of_string (arg 1 "300") in
    let seed = int_of_string (arg 2 "1") in
    let only = String.split_on_char ';' (arg 3 "") in
    let results = without_messages (fun () ->
        List.map (fun (name, property) ->
            only <> [""] && not (List.mem name only)
            || run name property ~count ~seed) properties) in
    if not (List.for_all Fun.id results) then exit 1
