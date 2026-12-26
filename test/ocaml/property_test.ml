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
    (* a goal that is a sequent, with a fact about the identifiers of the
    context that says what the goal says of its declaration *)
    let sequent_goal =
        if sequents && template = 5 then begin
            let (e, implication) =
                random_sequent st scope ~level ~depth:(depth - 1) in
            Some (e, Expr.Subst.app_expr (Expr.Subst.scons (small ())
                (Expr.Subst.shift 0)) implication)
        end else None in
    let facts = List.init (Random.State.int st 3) (fun k ->
        let e = match Random.State.int st 4 with
            | (1 | 2) when sequent_goal <> None ->
                snd (Option.get sequent_goal)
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
        | 5 when sequent_goal <> None -> fst (Option.get sequent_goal)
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

let intended case =
    { interpretation with choose = case.choice ; symbol = no_symbols }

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

let obligation sq =
    { Proof.T.id = Some 1 ; obl = noprops sq ; fingerprint = None ;
      kind = Ob_main }

let translate f sq = (f (obligation sq)).Proof.T.obl.core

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
                    { interpretation with choose = case.choice ; symbol ;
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
                    { interpretation with choose = case.choice ; symbol ;
                      propositional = true } sq case.point)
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

(* A module of a random specification.  The units are in the order in which
they are written, the declarations, definitions and expressions of a
substitution as well.  An `INSTANCE` with a parameter is
`I(a) == INSTANCE ...`. *)
type specification = {
    variables : string list ;
    constants : string list ;
    operator : string ;  (* a constant operator with one argument *)
    units : unit_ list ;
}
and unit_ =
    | Define of string * expr
    | Instantiate of {
        name : string ;
        parameter : bool ;
        states : expr list ;  (* for the variables of the module *)
        values : expr list ;  (* for its constants *)
        operation : expr ;
        module_name : string ;
        instantiated : specification ;
        }

(* What a unit defines: the names, and what is known of the operators,
in the order of the definitions.  In the name of a definition of an instance
with a parameter, "()" is the place of the argument, see `Generate.text`.
Operators with an operator argument are `None`: another operator cannot be
substituted in the meaning of their application, see `instance`. *)
let rec defined scope unit_ =
    match unit_ with
    | Define (name, e) -> [(name, Generate.definition scope e)]
    | Instantiate {name; parameter; instantiated; _} ->
        let (_, all) = all_defined instantiated in
        List.map (fun (nm, (id: identifier)) ->
            let id = if not parameter then id else {
                id with arity = id.arity + 1 ;
                max_argument = min 1 id.max_argument } in
            (name ^ (if parameter then "()!" else "!") ^ nm, id)) all

and declared_scope spec =
    { constant with arity = 1 ; max_argument = 2 }
    :: List.map (fun _ -> constant) spec.constants
    @ List.map (fun _ -> variable) spec.variables

(* The scope at the end of the module, and the definitions. *)
and all_defined spec =
    let visible (id: identifier) = if id.first_order then None else Some id in
    List.fold_left (fun (scope, all) unit_ ->
        let found = defined scope unit_ in
        (List.rev_append (List.map (fun (_, id) -> visible id) found) scope,
         all @ found))
        (List.map Option.some (declared_scope spec), []) spec.units

let declared_names spec =
    spec.operator :: List.rev_append spec.constants (List.rev spec.variables)

(* The meanings of the definitions of a module, innermost first, given those
of its declarations.  An instance is evaluated in a behavior whose states
have the values of the substituted expressions as additional components.  So
`ENABLED` and `\cdot` in the instantiated module bind the values of its
variables in the other states, and those of the variables of the enclosing
module in the arguments, independently (see `Expr.Wrapper`). *)
let rec meanings i spec declarations =
    List.fold_left (fun env unit_ -> match unit_ with
        | Define (name, e) ->
            Semantics.define i env (noprops (Operator (hint name, e))) :: env
        | Instantiate {parameter; states; values; operation; instantiated; _} ->
            let (_, all) = all_defined instantiated in
            let count = List.length all in
            let definition n = Meaning (fun args w ->
                let (env, args) = match args with
                    | a :: args when parameter -> (a :: env, args)
                    | _ -> (env, args) in
                let width = List.length (current w) in
                let w = map_states (fun w ->
                    current w @ List.map (fun e -> eval i env e w) states) w in
                let declarations =
                    meaning i env operation
                    :: List.rev_map (meaning i env) values
                    @ List.rev (List.mapi (fun k _ ->
                        Semantics.variable (width + k)) states) in
                let Meaning f =
                    List.nth (meanings i instantiated declarations) n in
                f args w) in
            List.init count definition @ env)
        declarations spec.units

(* The declarations and the other units. *)
let specification_text spec =
    let (_, text) = List.fold_left (fun (names, text) unit_ ->
        let line = match unit_ with
            | Define (name, e) ->
                let (parameters, body) = Generate.definition_text names e in
                Printf.sprintf "%s%s == %s\n" name parameters body
            | Instantiate {name; parameter; states; values; operation;
                    module_name; instantiated} ->
                let names = if parameter then "a" :: names else names in
                let substitution = List.filter_map (fun (nm, e) ->
                        let e = Generate.text names e in
                        (* `INSTANCE` replaces a parameter by the identifier
                        with the same name if nothing is said *)
                        if e = nm then None else Some (nm ^ " <- " ^ e))
                    (List.combine
                        (instantiated.variables @ instantiated.constants
                            @ [instantiated.operator])
                        (states @ values @ [operation])) in
                Printf.sprintf "%s%s == INSTANCE %s%s\n" name
                    (if parameter then "(a)" else "") module_name
                    (if substitution = [] then "" else
                        " WITH " ^ String.concat ", " substitution) in
        let found = match unit_ with
            | Define (name, _) -> [name]
            | Instantiate {instantiated; name; parameter; _} ->
                List.map (fun (nm, _) ->
                    name ^ (if parameter then "()!" else "!") ^ nm)
                    (snd (all_defined instantiated)) in
        (List.rev_append found names, text ^ line))
        (declared_names spec, "") spec.units in
    (Printf.sprintf "VARIABLES %s\nCONSTANTS %s, %s(_)\n"
        (String.concat ", " spec.variables)
        (String.concat ", " spec.constants) spec.operator, text)

let random_instance st scope name module_name instantiated =
    let parameter = Random.State.bool st in
    let scope = if parameter then Some constant :: scope else scope in
    let expr level = Generate.expr st scope ~level ~depth:2 in
    let index (p: identifier -> bool) =
        fst (List.find (fun (_, id) -> Option.fold ~none:false ~some:p id)
            (List.mapi (fun k id -> (k + 1, id)) scope)) in
    Instantiate { name ; parameter ; module_name ; instantiated ;
        (* the difference between a variable of the module and the expression
        that replaces it is greatest for a constant *)
        states = List.map (fun _ ->
            expr (if Random.State.int st 3 = 0 then 0 else 1))
            instantiated.variables ;
        values = List.map (fun _ ->
            (* often a declared constant or the parameter *)
            if Random.State.bool st then
                noprops (Ix (index (fun id -> id = constant)))
            else expr 0) instantiated.constants ;
        operation = noprops (Ix (index (fun id ->
            id = { constant with arity = 1 ; max_argument = 2 }))) }

let random_definitions st spec ~count =
    let rec go k spec =
        if k > count then spec
        else begin
            let (scope, _) = all_defined spec in
            let instances =
                List.length scope - List.length (declared_scope spec)
                - (k - 1) in
            (* preferably a definition that mentions one of an instance *)
            let rec search n =
                let e = Generate.body st scope ~level:2 ~depth:3 in
                let parameters = match e.core with
                    | Lambda (vs, _) -> List.length vs
                    | _ -> 0 in
                let mentions = ref (instances = 0 || n = 0) in
                let visitor = object
                    inherit [unit] Expr.Visit.iter as super
                    method expr (((), cx) as scx) e =
                        (match e.core with
                        | Ix j ->
                            let j = j - parameters - Deque.size cx in
                            if j >= k && j < k + instances then
                                mentions := true
                        | _ -> ());
                        super#expr scx e
                end in
                visitor#expr ((), Deque.empty) (match e.core with
                    | Lambda (_, body) -> body
                    | _ -> e);
                if !mentions then e else search (n - 1) in
            let e = search 5 in
            go (k + 1) { spec with units = spec.units
                @ [Define (Printf.sprintf "D%d" k, e)] }
        end in
    go 1 spec

(* The definitions of an instantiated module.

A random module `Inner` is instantiated in a random module, by the parser and
the elaborator of tlapm, directly or through another random module
`Middle`.  The instances may have a parameter.  The last definition is
applied to random arguments, and its value is compared to its meaning (see
`meanings`).

With `chain`, the module starts with an operator that primes its argument,
with one that applies an operator, and with one that does this within
`ENABLED`, and has more definitions: what a definition does with its argument
is then often hidden in others. The last one is applied to variables. *)
let instance ?(chain=false) ~nested after st =
    (* An operator that is not Leibniz is applied to the substituted
    expressions, not to the variables of the module: this is not what is
    computed here. *)
    let rec leibniz_operator st scope =
        let e = Generate.operator st scope ~level:1 ~depth:2 in
        if (Generate.definition scope e).max_argument = 2 then e
        else leibniz_operator st scope in
    let outer_cx = Deque.of_list (List.map (fun (h, _) -> noprops h)
        (declared ~parameters:false)) in
    let empty = { variables = ["x"; "y"] ; constants = ["c"; "d"] ;
        operator = "G" ; units = [] } in
    let units = if not chain then [] else begin
        let ix n = noprops (Ix n) in
        let apply op args = noprops (Apply (noprops op, args)) in
        [ Define ("P", noprops (Lambda ([(hint "p", Shape_expr)],
            apply (Internal B.Prime) [ix 1])));
          Define ("A", noprops (Lambda (
            [(hint "F", Shape_op 1); (hint "p", Shape_expr)],
            apply (Ix 2) [ix 1])));
          (* ENABLED (u' # F(p)) *)
          Define ("E", noprops (Lambda (
            [(hint "F", Shape_op 1); (hint "p", Shape_expr)],
            apply (Internal B.ENABLED) [apply (Internal B.Neq) [
                apply (Internal B.Prime) [ix 7];
                apply (Ix 2) [ix 1]]]))) ]
    end in
    let inner = random_definitions st ~count:(if chain then 4 else 2) {
        units ;
        variables = (if nested then ["u"] else ["u"; "v"]) ;
        constants = ["k"] ; operator = "H" } in
    (* apply the last definition, if it has parameters, to variables *)
    let inner = if not chain then inner else begin
        let (scope, all) = all_defined inner in
        let (_, (id: identifier)) = List.nth all (List.length all - 1) in
        let find p = List.filteri (fun k _ -> p (List.nth scope k))
            (List.init (List.length scope) (fun k -> noprops (Ix (k + 1)))) in
        let variables = find ((=) (Some variable)) in
        let argument _ = List.nth variables
            (Random.State.int st (List.length variables)) in
        let arguments = if id.first_order
            then [noprops (Ix (List.length all)); argument ()]
            else List.init id.arity argument in
        if arguments = [] then inner else { inner with units = inner.units
            @ [Define ("Z", noprops (Apply (noprops (Ix 1), arguments)))] }
    end in
    let (used, modules) =
        if not nested then ("Inner", [("Inner", inner)])
        else begin
            let middle = { empty with
                variables = ["p"] ; constants = ["m"; "k"] ; operator = "K" } in
            let (scope, _) = all_defined middle in
            let middle = random_definitions st ~count:1 { middle with
                units = [random_instance st scope "J" "Inner" inner] } in
            ("Middle", [("Inner", inner); ("Middle", middle)])
        end in
    let instantiated = List.assoc used modules in
    let outer =
        let (scope, _) = all_defined empty in
        { empty with
            units = [random_instance st scope "I" used instantiated] } in
    let content =
        let (declarations, units) = specification_text outer in
        let submodules = List.map (fun (name, spec) ->
            let (declarations, units) = specification_text spec in
            Printf.sprintf "---- MODULE %s ----\n%s%s====\n" name
                declarations units) modules in
        let submodules = String.concat "" submodules in
        (* SANY rejects a submodule that declares a name again *)
        let first = Random.State.bool st || !Tlapm_lib__.Params.parser_backend = Sany in
        "---- MODULE Outer ----\n"
        ^ (if first then submodules ^ declarations
            else declarations ^ submodules)
        ^ units ^ "====\n" in
    let (outer_scope, all) = all_defined outer in
    (* one of the last definitions *)
    let position = Random.State.int st (min 2 (List.length all)) in
    let (name, (id: identifier)) =
        List.nth all (List.length all - 1 - position) in
    let outer_scope =
        List.filteri (fun k _ -> k >= List.length all) outer_scope in
    let parameters = List.length (String.split_on_char '(' name) - 1 in
    let argument _ = Generate.expr st outer_scope ~level:1 ~depth:2 in
    let arguments = List.init parameters argument
        @ if id.first_order then
            [leibniz_operator st outer_scope; argument ()]
        else List.init (id.arity - parameters) argument in
    let (declarations, point) = random_model ~parameters:false st in
    let case = {
        sq = { context = outer_cx ; active = noprops (String content) } ;
        declarations ; point ; choice = random_choice st } in
    (case, fun () ->
        let i = intended case in
        (* the meanings of the outer declarations; `e` is not one here *)
        let outer_env = match List.rev case.declarations with
            | _ :: env -> env
            | [] -> assert false in
        let Meaning d = List.nth (meanings i outer outer_env) position in
        let expected = d (List.map (meaning i outer_env) arguments) point in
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
        let op = noprops (Ix (find (String.concat "" (
            List.concat_map (String.split_on_char ')')
                (String.split_on_char '(' name))))) in
        let e = match arguments with
            | [] -> op
            | _ -> noprops (Apply (op,
                List.map (Expr.Subst.app_expr shift) arguments)) in
        let e = match after cx e with
            | e -> e
            (* `I!D`, for an instance `I(a) == INSTANCE ...`, is not
            supported as the name of an operator that is passed. *)
            | exception Failure msg when chain && msg = "Expr.Levels: ARITY" ->
                raise (Unsupported "an operator of an instance is passed") in
        let env = Deque.fold_left (fun env h -> match h.core with
            | Defn (d, _, _, _) -> Semantics.define i env d :: env
            | _ -> env) outer_env cx in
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

(* The levels recorded in the expressions of `e`, in a fixed order, after they
have been computed. The computation does not visit an expression that has a
record. *)
let levels_in e =
    let levels = ref [] in
    let visitor = object
        inherit [unit] Expr.Visit.iter as super
        method expr ((_, cx) as scx) e =
            let record =
                if Expr.Levels.has_level e then
                    Some (Expr.Levels.get_level e,
                        Expr.Levels.get_level_weights e)
                else None in
            levels := (cx, e, record) :: !levels ;
            super#expr scx e
    end in
    visitor#expr ((), Deque.empty) (Expr.Levels.compute_level Deque.empty e) ;
    !levels

(* `Ok` if all levels, and dependencies on arguments, of `levels` are at least
those of `others`. *)
let not_smaller levels others =
    let smaller ((_, _, record), (_, _, record')) =
        match record, record' with
        | Some (level, weights), Some (level', weights') ->
            level < level'
            || List.length weights = List.length weights'
            && List.exists2 (fun w w' -> not w && w') weights weights'
        | _ -> false in
    match List.find_opt smaller (List.combine levels others) with
    | Some ((cx, e, Some (level, weights)), (_, _, Some (level', weights'))) ->
        let show level weights = Printf.sprintf "%d (%s)" level
            (String.concat ", " (List.map string_of_bool weights)) in
        Wrong (Format.asprintf "level %s instead of %s for@.%a"
            (show level weights) (show level' weights')
            (Expr.Fmt.pp_print_expr (cx, Ctx.dot)) e)
    | _ -> Ok

(* The computation of levels identifies declarations and parameters by name. If
all have the same name, then the levels and the dependencies on arguments that
it finds can only be larger, for each expression in the obligation. *)
let level_names st =
    let case = random_case st
        ~level:3 ~depth:4 ~definitions:3 ~sequents:true ~visibility:Hidden in
    (case, fun () ->
        let same = "a" in
        let renaming = object
            inherit [unit] Expr.Visit.map_rename
            method rename _ h name =
                let h = match h.core with
                    | Fresh (nm, shp, k, dom) ->
                        Fresh (same @@ nm, shp, k, dom) @@ h
                    | Flex nm -> Flex (same @@ nm) @@ h
                    | _ -> h in
                (h, same @@ name)
        end in
        let e = noprops (Sequent case.sq) in
        let renamed = renaming#expr ((), Deque.empty) e in
        let (levels, others) = (levels_in e, levels_in renamed) in
        not_smaller others levels)

(* The levels are recorded in the expressions, and a function that rewrites an
expression can leave a record in the result. No record is smaller than what
is computed without them. *)
let recorded_levels st =
    let case = random_case st
        ~level:3 ~depth:4 ~definitions:3 ~sequents:true ~visibility:Hidden in
    let rewrite = choose st [(fun _ e -> e); expand; lambdify;
        Expr.Enabled_rules.rewrites] in
    (case, fun () ->
        let cx = Deque.empty in
        let e = Expr.Levels.compute_level cx (noprops (Sequent case.sq)) in
        (* as `Backend.Prep` does *)
        let e = Expr.Levels.rm_expr_level cx (Expr.Elab.normalize cx e) in
        let e = rewrite cx (Expr.Wrapper_normal.normalize cx e) in
        let without_records = object
            inherit [unit] Expr.Visit.map as super
            method expr scx e =
                super#expr scx (Expr.Levels.rm_level e)
            method hyp scx h =
                let (scx, h) = super#hyp scx h in
                (scx, Expr.Levels.rm_level h)
            method defn scx df = Expr.Levels.rm_level (super#defn scx df)
        end in
        let clean = without_records#expr ((), cx) e in
        not_smaller (levels_in e) (levels_in clean))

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
arguments that have the same value in the current state. If the definition has
an operator parameter, this is so for the operators for which it is said to
be Leibniz. In an operator, its value depends only on the values of the
applications of the operator at the current point. *)
let leibniz st =
    let seed = Random.State.bits st in
    analysis (fun cx _ env _ _ points ->
        let any k w = List.nth universe
            (Hashtbl.hash (seed, k, current w, index w) mod List.length universe) in
        let argument k = Meaning (fun _ w -> any k w) in
        let agrees_at w k k' = Meaning (fun _ w' ->
            if current w' = current w then any k w' else any k' w') in
        let operator_agrees_at w (Meaning f) = Meaning (fun args w' ->
            if w' = w then f args w' else any 2 w') in
        (* the operators of the context, with their meanings, and `'` *)
        let operators =
            (noprops (Internal B.Prime),
             Meaning (fun args w -> match args with
                | [Meaning f] -> f [] (next w)
                | _ -> raise (Unsupported "prime")))
            :: List.concat (List.mapi (fun j d ->
                match (get_val_from_id cx (j + 1)).core with
                | Fresh (_, Shape_op 1, _, _)
                | Defn ({core = Operator (_,
                    {core = Lambda ([_, Shape_expr], _)})}, _, _, _) ->
                    [(noprops (Ix (j + 1)), d)]
                | _ -> []) env) in
        let e = noprops (Internal B.TRUE) in
        let check j args test =
            let op = noprops (Ix (j + 1)) in
            List.map2 (fun leibniz test ->
                if not leibniz then Vacuous
                else if List.for_all test points then Ok
                else Wrong (hyp_name (get_val_from_id cx (j + 1))
                    ^ " is not Leibniz"))
                (Expr.SubstOp.are_leibniz_args cx op args) test in
        let results = List.concat (List.mapi (fun j (Meaning d) ->
            match (get_val_from_id cx (j + 1)).core with
            | Defn ({core = Operator (_, {core = Lambda ([_, Shape_expr], _)})},
                    _, _, _) ->
                check j [e] [fun w ->
                    d [argument 0] w = d [agrees_at w 0 1] w]
            | Defn ({core = Operator (_, {core = Lambda (
                    [(_, Shape_op 1); (_, Shape_expr)], _)})}, _, _, _) ->
                List.concat_map (fun (op, f) ->
                    check j [op; e] [
                        (fun w -> d [f; argument 0] w
                            = d [operator_agrees_at w f; argument 0] w);
                        (fun w -> d [f; argument 0] w
                            = d [f; agrees_at w 0 1] w)]) operators
            | _ -> [Vacuous]) env) in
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
        ~level:2 ~depth:2 ~definitions:(Random.State.int st 2)
        ~sequents:false ~visibility:Hidden in
    let e = noprops (Sequent case.sq) in
    (case, fun () ->
        let sq = case.sq and sq' = match (edit st e).core with
            | Sequent sq -> sq
            | _ -> assert false in
        let fingerprint sq =
            Backend.Fingerprints.fingerprint ~normalize:Backend.Prep.normalize
                (obligation sq) in
        let edited = match fingerprint sq' with
            | fingerprint -> Some fingerprint
            (* incorrect level or number of arguments *)
            | exception Failure _ -> None in
        if Some (fingerprint sq) <> edited then Vacuous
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

(* What the back-ends receive for an obligation does not depend on the body of
a hidden definition, if the fingerprint does not. Here the body is replaced by
another one. Some of the other definitions are usable, and `LET`s and
operators with operator parameters occur in the bodies. In half of the cases
the first body is

    LET S(F(_), q) == F(q) IN S(LAMBDA u : a, b)

which is `a`, but this shows only when `S` is expanded, and the second one is
`a = b`. *)
let hidden_definitions st =
    let case = random_case ~parameters:(Random.State.bool st) st
        ~level:(2 + Random.State.int st 2) ~depth:2 ~definitions:3
        ~sequents:true ~visibility:Hidden in
    let hyps = List.mapi (fun i h ->
        let h = match h.core with
            | Defn (df, wd, _, ex) when Random.State.bool st ->
                Defn (df, wd, Visible, ex) @@ h
            | _ -> h in
        (* Different names: which numbers the front-ends add to equal names
        depends on the definitions that are not used, too. *)
        match h.core with
        | Fact _ -> h
        | _ -> Frontend.Coalesce.set_hyp_name h
            (Printf.sprintf "%s_%d" (hyp_name h) i))
        (Deque.to_list case.sq.context) in
    let case = { case with sq = { case.sq with context = Deque.of_list hyps } } in
    let hidden = List.concat (List.mapi (fun i h -> match h.core with
        | Defn (_, _, Hidden, _) -> [i]
        | _ -> []) hyps) in
    (case, fun () ->
        if hidden = [] then Vacuous else
        let position = choose st hidden in
        let shapes e = match e.core with
            | Lambda (vs, _) -> List.map snd vs
            | _ -> [] in
        (* the scope of the definition at `position` *)
        let scope = List.fold_left (fun scope h ->
            let id = match h.core with
                | Flex _ | Fresh (_, Shape_expr, State, _) -> Some variable
                | Fresh (_, Shape_expr, _, _) -> Some constant
                | Fresh (_, Shape_op _, kind, _) ->
                    let level = if kind = Constant then 0 else 2 in
                    Some { level ; arity = 1 ; first_order = false ;
                           max_argument = 1 }
                | Defn ({core = Operator (_, e)}, _, _, _) ->
                    Some (Generate.definition scope e)
                | _ -> None in
            id :: scope) [] (List.filteri (fun i _ -> i < position) hyps) in
        let two_bodies e =
            let parameters = match e.core with
                | Lambda (vs, _) -> vs
                | _ -> [] in
            let scope = List.rev_append (List.map (fun (_, shp) ->
                Some (match shp with
                    | Shape_expr -> constant
                    | Shape_op arity ->
                        { constant with arity ; max_argument = 1 }))
                parameters) scope in
            let expr () = Generate.expr st scope
                ~level:(Random.State.int st 3) ~depth:2 in
            let a = expr () and b = expr () in
            let ix n = noprops (Ix n) in
            let shift n = Expr.Subst.app_expr (Expr.Subst.shift n) in
            let s = noprops (Operator (hint "S", noprops (Lambda (
                [(hint "F", Shape_op 1); (hint "q", Shape_expr)],
                noprops (Apply (ix 2, [ix 1])))))) in
            let ignoring_b = noprops (Let ([s], noprops (Apply (ix 1, [
                noprops (Lambda ([(hint "u", Shape_expr)], shift 2 a));
                shift 1 b])))) in
            let both = noprops (Apply (noprops (Internal B.Eq), [a; b])) in
            let definition e = if parameters = [] then e
                else noprops (Lambda (parameters, e)) in
            (definition ignoring_b, definition both) in
        let another e =
            let rec search k =
                if k = 0 then None else
                let e' = Generate.body st scope ~level:2 ~depth:3 in
                if shapes e' = shapes e then Some e' else search (k - 1) in
            search 20 in
        let with_body e =
            { case.sq with context = Deque.of_list (List.mapi (fun i h ->
                match h.core with
                | Defn ({core = Operator (name, _)} as df, wd, vis, ex)
                        when i = position ->
                    Defn (Operator (name, e) @@ df, wd, vis, ex) @@ h
                | _ -> h) hyps) } in
        let e = match (List.nth hyps position).core with
            | Defn ({core = Operator (_, e)}, _, _, _) -> e
            | _ -> assert false in
        let bodies =
            if Random.State.bool st then Some (two_bodies e)
            else Option.map (fun e' -> (e, e')) (another e) in
        match bodies with None -> Vacuous | Some (e, e') ->
        let sq = with_body e and sq' = with_body e' in
        let prepare sq =
            let e = noprops (Sequent sq) in
            match (Expr.Levels.compute_level Deque.empty e).core with
            | Sequent sq -> obligation sq
            | _ -> assert false in
        let ob = prepare sq and ob' = prepare sq' in
        let normalize = Backend.Prep.normalize in
        let fingerprint = Backend.Fingerprints.fingerprint ~normalize in
        if fingerprint ob <> fingerprint ob' then Vacuous else
        let without_bodies sq =
            { sq with context = Deque.map (fun _ h -> match h.core with
                | Defn ({core = Operator (name, _)} as df, wd, vis, ex) ->
                    let e = noprops (Internal B.TRUE) in
                    Defn (Operator (name, e) @@ df, wd, vis, ex) @@ h
                | _ -> h) sq.context } in
        let rewrite f ob =
            let e = f Deque.empty (noprops (Sequent ob.Proof.T.obl.core)) in
            match e.core with
            | Sequent sq -> obligation sq
            | _ -> assert false in
        let expand ~expand_enabled ~expand_cdot = rewrite (fun cx e ->
            Expr.Action.expand_action_operators cx e
                ~expand_enabled ~expand_cdot ~autouse:false
                ~used_identifiers:[]) in
        let action = Frontend.Action.process_obligation in
        let translations = [
            ("actions", action);
            ("temporal logic", Frontend.Pltl.process_obligation);
            ("ExpandENABLED", fun ob ->
                action (expand ~expand_enabled:true ~expand_cdot:false ob));
            ("ExpandCdot", fun ob ->
                action (expand ~expand_enabled:false ~expand_cdot:true ob));
            ("ENABLEDrewrites", rewrite Expr.Enabled_rules.rewrites);
            ("ENABLEDaxioms", rewrite Expr.Enabled_rules.axioms);
            ("ENABLEDrules", rewrite Expr.Enabled_rules.rules);
            ("LevelComparison", rewrite Expr.LevelComparison.check_level_change);
            ] in
        let show_body e =
            let cx = Deque.of_list
                (List.filteri (fun i _ -> i < position) hyps) in
            Expr.Fmt.string_of_expr cx e in
        let result f ob =
            match show_sequent (without_bodies (f (normalize ob)).Proof.T.obl.core) with
            | text -> text
            | exception Failure msg -> "refused: " ^ msg in
        (* A level error can be in a definition that is not used, on which the
        fingerprint does not depend, and neither does the meaning of the
        obligation. *)
        let level_error = "refused: Expr.Levels: LEVEL" in
        let differ f =
            let text = result f ob and text' = result f ob' in
            text <> text' && text <> level_error && text' <> level_error in
        match List.find_opt (fun (_, f) -> differ f) translations with
        | None -> Ok
        | Some (name, f) -> Wrong (Printf.sprintf
            "for\n%s\nwith the body\n%s\n---- or ----\n%s\nthe same fingerprint, but another translation (%s):\n\
             %s\n---- and ----\n%s"
            (show_sequent sq') (show_body e) (show_body e') name (result f ob) (result f ob')))

let properties = [
    ("fingerprints", fingerprints);
    ("fingerprints, hidden definitions", hidden_definitions);
    ("levels, equal names", level_names);
    ("levels, records", recorded_levels);
    ("levels", levels);
    ("rigid expressions", rigid);
    ("state-level expressions", state_level);
    ("next-state expressions", next_state);
    ("times", time);
    ("Leibniz operators", leibniz);
    ("first-order translation", first_order);
    ("temporal translation", temporal);
    ("normalization", same_value Expr.Elab.normalize);
    ("INSTANCE", instance ~nested:false unchanged);
    ("INSTANCE, normal form", instance ~nested:false normalized);
    ("INSTANCE, expansion", instance ~nested:false (fun cx e ->
        expand cx (normalized cx e)));
    ("INSTANCE, chains", instance ~chain:true ~nested:false unchanged);
    ("INSTANCE, chains, expansion",
        instance ~chain:true ~nested:false (fun cx e ->
            expand cx (normalized cx e)));
    ("INSTANCE of INSTANCE", instance ~nested:true unchanged);
    ("INSTANCE of INSTANCE, normal form", instance ~nested:true normalized);
    ("INSTANCE of INSTANCE, expansion", instance ~nested:true (fun cx e ->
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
                Wrong ("exception " ^ Printexc.to_string exn)
            (* the arities are correct in all random expressions *)
            | exception Failure msg when msg = "Expr.Levels: ARITY" ->
                Wrong msg) with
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
            if Sys.getenv_opt "REFUSED" = Some msg then
                print_endline (show_sequent case.sq);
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
