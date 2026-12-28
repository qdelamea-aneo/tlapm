(* Tables of examples for the functions that decide whether an operator can
be substituted, primed, or taken out of ENABLED. The examples are definitions
of a module in the syntax of TLA+. *)
open Tlapm_lib
open Property
open Expr.T
module Deque = Util.Deque


let failures = ref 0
let count = ref 0

let check group name expected actual =
    incr count;
    if expected <> actual then begin
        incr failures;
        Printf.printf "WRONG %s, %s: expected %b\n" group name expected
    end


(* The context at the end of a module with the given units. *)
let context (units: string): ctx =
    let content = "---- MODULE Example ----\n" ^ units ^ "\n====\n" in
    match modctx_of_string ~content ~filename:"Example.tla" ~loader_paths:[]
        ~prefer_stdlib:false with
    | Error (_, msg) -> failwith msg
    | Ok (_, m) ->
        List.fold_left (fun cx mu ->
            Deque.append_list cx (Module.T.hyps_of_modunit mu))
            Deque.empty m.core.body

(* The index of a definition or declaration, and its body. *)
let index cx name =
    match Deque.find ~backwards:true cx (fun h -> hyp_name h = name) with
    | Some (n, _) -> n + 1
    | None -> failwith ("no " ^ name)

let body cx name =
    match (get_val_from_id cx (index cx name)).core with
    | Defn ({core = Operator (_, e)}, _, _, _) ->
        (cx_front cx (index cx name), e)
    | _ -> failwith (name ^ " is not defined")


let declarations = "VARIABLES x, y\nCONSTANTS c, S, F(_)\n"

(* definition, rigid, state-level, next-state *)
let test_rigid () =
    let rows = [
        ("c = 1",                           true, true, true);
        ("F(c)",                            true, true, true);
        ("\\A b \\in S : b = c",            true, true, true);
        ("[](c = 1)",                       true, false, true);
        ("ENABLED (c' = c)",                true, true, true);
        ("c'",                              true, false, true);
        ("x",                               false, true, false);
        ("x = x",                           false, true, false);
        ("F(x)",                            false, true, false);
        (* `x'` is bound here, so the value is the same in all states *)
        ("ENABLED (x' = 1)",                false, true, true);
        ("ENABLED (x' = y)",                false, true, false);
        ("x'",                              false, false, true);
        ("F(x') = c",                       false, false, true);
        ("(x + y)' = c",                    false, false, true);
        ("x' = y",                          false, false, false);
        ("UNCHANGED x",                     false, false, false);
        ("Const",                           true, true, true);
        ("State",                           false, true, false);
        ("State'",                          false, false, true);
        ("Hidden(c)",                       false, true, false);
        ("LET t == c IN t = 1",             true, true, true);
        ("LET t == x IN t = 1",             false, true, false);
        ("LET t == x' IN t = 1",            false, false, true);
        ] in
    let definitions = "Const == c + 1\nState == x + 1\nHidden(p) == x = p\n" in
    let units = List.mapi (fun k (e, _, _, _) ->
        Printf.sprintf "D%d == %s" k e) rows in
    let cx = context ("EXTENDS Naturals\n" ^ declarations ^ definitions
        ^ String.concat "\n" units) in
    List.iteri (fun k (name, rigid, state, next) ->
        let (cx, e) = body cx (Printf.sprintf "D%d" k) in
        let e = Expr.Levels.recompute_level cx e in
        let open Expr.Rigid in
        check "is_rigid" name rigid (is_rigid Obligation cx e);
        check "is_state_level" name state (is_state_level cx e);
        check "is_next_state" name next (is_next_state cx e)) rows

(* A parameter can stand for any expression. *)
let test_parameters () =
    let cx = context (declarations ^ "D(p) == p = c\nE(p) == LET t == p IN t") in
    let parameter name =
        match body cx name with
        | cx, { core = Lambda (vs, e) } ->
            let hyps = List.map (fun (v, shp) ->
                Fresh (v, shp, Unknown, Unbounded) @@ v) vs in
            (Deque.append_list cx hyps, e)
        | _ -> assert false in
    let (cx_d, d) = parameter "D" in
    let open Expr.Rigid in
    check "parameter" "D" true (has_free_parameter cx_d d);
    check "parameter" "D, rigid" false (is_rigid Obligation cx_d d);
    check "parameter" "D, state-level" false (is_state_level cx_d d);
    (* the operator `t` of the LET, in the scope of the parameter *)
    let (cx_e, e) = parameter "E" in
    begin match e.core with
    | Let ([t], u) ->
        let cx = Deque.snoc cx_e (Defn (t, User, Visible, Local) @@ t) in
        check "parameter" "through LET" false (is_rigid Obligation cx u)
    | _ -> assert false
    end;
    (* constants of a module that is being instantiated *)
    let base = Deque.size cx in
    let ix name = noprops (Ix (index cx name)) in
    check "instance" "a constant of the module" false
        (is_rigid (Before_instance base) cx (ix "c"));
    check "instance" "a definition" false
        (is_rigid (Before_instance base) cx (ix "D"));
    let bound = Fresh (noprops "b", Shape_expr, Constant, Unbounded) in
    let cx = Deque.snoc cx (noprops bound) in
    check "instance" "a bound constant" true
        (is_rigid (Before_instance base) cx (noprops (Ix 1)))

(* definition of an operator, arguments in which it is Leibniz *)
let test_leibniz () =
    let rows = [
        ("(p) == p = 1",                        [true]);
        ("(p) == p' = 1",                       [false]);
        ("(p) == ENABLED (x' = p)",             [false]);
        ("(p) == [](p = 1)",                    [false]);
        ("(p) == [x' = 1]_p",                   [false]);
        ("(p, q) == p = q'",                    [true; false]);
        ("(p) == F(p)",                         [true]);
        ("(p) == Prime(p)",                     [false]);
        ("(p) == Same(p)",                      [true]);
        ("(p) == Second(p, x) /\\ Second(x, p)", [false]);
        ("(p) == LET t == p IN t'",             [false]);
        ("(p) == LET t == p' IN x",             [true]);
        ("(p) == LET t(q) == q' IN t(p)",       [false]);
        ("(p) == LET t(q) == q IN t(p)",        [true]);
        ("(p) == LET t == p IN LET u == t IN u'", [false]);
        ("(p) == \\A p1 \\in p : p1 = x'",      [true]);
        ("(p) == \\A b : (b = p)'",             [false]);
        ("(p) == x'",                           [true]);
        (* operators passed to operator parameters *)
        ("(p) == Ap(Same, p)",                  [true]);
        ("(p) == Ap(Prime, p)",                 [false]);
        ("(p) == Ap(LAMBDA q : q, p)",          [true]);
        ("(p) == Ap(LAMBDA q : q', p)",         [false]);
        ("(p) == Ap(LAMBDA q : q' = p, x)",     [true]);
        ("(p) == Ap(LAMBDA q : q = p', x)",     [false]);
        ("(p) == Ap(LAMBDA q : Ap(Prime, q), p)", [false]);
        ("(p) == Nest(Prime, p)",               [false]);
        ("(p) == Nest(Same, p)",                [true]);
        ("(p, q) == Swap(Prime, Same, p, q)",   [true; false]);
        ("(p) == Ap(F, p)",                     [true]);
        ("(p) == Twice(=, p)",                  [true]);
        ("(p) == LET t(q) == q' IN Ap(t, p)",   [false]);
        ("(p) == LET t(q) == q IN Ap(t, p)",    [true]);
        ("(p) == LET t(G(_)) == G(p) IN t(Prime)", [false]);
        ("(p) == LET t(G(_)) == G(p) IN t(Same)", [true]);
        ("(p) == LET t(G(_)) == LET u == Ap(G, p) IN u IN t(Prime)", [false]);
        ("(p) == ApPrime(Same, p)",             [false]);
        ] in
    let definitions = "Prime(p) == p'\nSame(p) == p\nSecond(p, q) == p = q'\n\
        Ap(G(_), p) == G(p)\nNest(G(_), p) == Ap(LAMBDA q : Ap(G, q), p)\n\
        Two(G(_), H(_), p, q) == G(p) = H(q)\n\
        Swap(G(_), H(_), p, q) == Two(H, G, p, q)\n\
        Twice(G(_, _), p) == G(p, p)\n\
        ApPrime(G(_), p) == Ap(LAMBDA q : G(q)', p)\n" in
    let units = List.mapi (fun k (e, _) -> Printf.sprintf "D%d%s" k e) rows in
    let cx = context (declarations ^ definitions ^ String.concat "\n" units) in
    List.iteri (fun k (name, expected) ->
        let name' = Printf.sprintf "D%d" k in
        let n = index cx name' in
        let args = List.map (fun _ -> noprops (Ix (index cx "x"))) expected in
        List.iteri (fun i (leibniz, actual) ->
            check "are_leibniz_args" (Printf.sprintf "%s, %d" name i)
                leibniz actual)
            (List.combine expected
                (Expr.SubstOp.are_leibniz_args cx (noprops (Ix n)) args));
        check "is_leibniz" name (List.for_all Fun.id expected)
            (Expr.SubstOp.is_leibniz cx (noprops (Ix n)))) rows;
    let is_leibniz e = Expr.SubstOp.is_leibniz cx (noprops e) in
    check "is_leibniz" "builtin '" false (is_leibniz (Internal Builtin.Prime));
    check "is_leibniz" "builtin +" true (is_leibniz (Internal Builtin.Plus));
    check "is_leibniz" "a constant operator" true (is_leibniz (Ix (index cx "F")));
    let declare kind = noprops (Fresh (noprops "A", Shape_op 1, kind, Unbounded)) in
    List.iter (fun (kind, expected) ->
        let cx = Deque.snoc cx (declare kind) in
        check "is_leibniz" "a declared operator" expected
            (Expr.SubstOp.is_leibniz cx (noprops (Ix 1)));
        check "are_leibniz_args" "a declared operator" true
            (Expr.SubstOp.are_leibniz_args cx (noprops (Ix 1))
                [noprops (Ix 1)] = [expected]))
        [ (Constant, true); (State, false); (Action, false);
          (Temporal, false); (Unknown, false) ];
    (* the stored conditions *)
    let sq = noprops (Sequent { context = cx ; active = noprops (Num ("0", "")) }) in
    let cx = match (Expr.SubstOp.compute_subst Deque.empty sq).core with
        | Sequent sq -> sq.context
        | _ -> assert false in
    let open Expr.SubstOp in
    List.iter (fun (name, expected) ->
        match (get_val_from_id cx (index cx name)).core with
        | Defn (df, _, _, _) ->
            check "leibniz_args" name true (leibniz_args df = expected)
        | _ -> assert false)
        [ ("Prime", [| Never |]);
          ("Ap", [| If []; If [0] |]);
          ("Nest", [| If []; If [0] |]);
          ("Swap", [| If []; If []; If [1]; If [0] |]);
          ("ApPrime", [| Never; Never |]) ]

(* definition of an operator, where it evaluates its arguments *)
let test_evaluation () =
    let open Expr.Evaluation in
    let rows = [
        ("(p) == p = x",                        [Free]);
        ("(p) == p' = x",                       [Next]);
        ("(p) == ENABLED (x' = Prime(p))",      [Bound]);
        ("(p) == ENABLED (x' = Ap(Prime, p))",  [Bound]);
        ("(p) == Ap(Prime, p)",                 [Next]);
        ("(p) == p' = 0 /\\ ENABLED (x' = p)",  [Bound]);
        ("(p) == ENABLED (x' = p)",             [Current]);
        ("(p) == ENABLED (x' = p')",            [Bound]);
        ("(p) == Bind(p)",                      [Bound]);
        ("(p, q) == Bind(p) /\\ q",             [Bound; Free]);
        (* operators passed to operator parameters *)
        ("(p) == Ap(Same, p)",                  [Free]);
        ("(p) == Ap(Bind, p)",                  [Bound]);
        ("(p) == Ap(LAMBDA q : Bind(q), p)",    [Bound]);
        ("(p) == Ap(LAMBDA q : Ap(Bind, q), p)", [Bound]);
        ("(p) == LET t(G(_)) == G(p) IN t(Same)", [Free]);
        ("(p) == LET t(G(_)) == G(p) IN t(Bind)", [Bound]);
        ("(p) == LET t(G(_)) == ENABLED (x' = G(p)) IN t(Prime)", [Bound]);
        ("(p) == Ap(LAMBDA q : ENABLED (x' = q), p)", [Current]);
        ("(p) == ENABLED (x' = y /\\ Ap(LAMBDA q : ENABLED (x' = q), p))",
            [Current]);
        ("(p) == Ap(LAMBDA q : ENABLED (x' = q), p')", [Bound]);
        ("(p) == ENABLED (x' = y /\\ Ap(LAMBDA q : q = x', p))", [Current]);
        ("(p) == ENABLED (x' = y /\\ Ap(LAMBDA q : q' = x', p))", [Bound]);
        ] in
    let definitions =
        "Same(p) == p\nPrime(p) == p'\nBind(p) == ENABLED (x' = p')\nAp(G(_), p) == G(p)\n" in
    let units = List.mapi (fun k (e, _) -> Printf.sprintf "D%d%s" k e) rows in
    let cx = context (declarations ^ definitions ^ String.concat "\n" units) in
    List.iteri (fun k (name, expected) ->
        let n = index cx (Printf.sprintf "D%d" k) in
        check "arguments" name true
            (arguments (new_memo ()) cx n (List.length expected) = expected))
        rows

(* The rule LevelComparison: the declarations of the nested sequent, its
conclusion, the declarations of the goal, the goal *)
let test_level_comparison () =
    let rows = [
        ("NEW ACTION a", "a => a", "x' = 1", false);  (* not a declaration *)
        ("NEW ACTION a", "a => a", "A => A", true);
        ("NEW ACTION a", "a => a", "P => P", true);
        ("NEW ACTION a, NEW ACTION b", "a => b", "A => A", true);
        ("NEW STATE a", "a = c", "P = c", true);
        ("NEW STATE a", "a = c", "A = c", false);
        ("NEW STATE a", "a = c", "P = d", false);
        ("NEW CONSTANT a", "a' = a", "P' = P", false);
        ("NEW CONSTANT a", "a' = a", "c' = c", true);
        ("NEW CONSTANT a", "\\A b : b = a", "\\A b : b = b", false);
        ("NEW CONSTANT a", "\\A b : b = a", "\\A e : e = c", true);
        ("NEW VARIABLE x", "x' = x", "x' = x", true);
        ("NEW VARIABLE z", "z' = z", "x' = x", false);
        ("NEW ACTION a, a", "a", "A", false);
        ("NEW a \\in {c}", "a = c", "d = c", false);
        ("NEW ACTION a(_)", "a(c)", "Act1(c)", true);
        ("NEW ACTION a(_)", "a(c)", "Act1(d)", false);
        ("NEW ACTION a(_)", "a(c)", "A", false);
        ] in
    let cx = context (
        "VARIABLES x, y\nCONSTANTS c, d\n\
         P == x = 1\nA == x' = 1\nAct1(p) == x' = p\n"
        ^ String.concat "\n" (List.mapi (fun k (hs, e, goal, _) ->
            Printf.sprintf
                "THEOREM T%d == ASSUME ASSUME %s PROVE %s PROVE %s" k hs e goal)
            rows)) in
    List.iteri (fun k (hs, e, goal, expected) ->
        let (cx, e') = body cx (Printf.sprintf "T%d" k) in
        let actual = match Expr.LevelComparison.check_level_change cx e' with
            | _ -> true
            | exception Failure _ -> false in
        check "LevelComparison"
            (Printf.sprintf "ASSUME %s PROVE %s, for %s" hs e goal)
            expected actual) rows

(* The names of `Expr.Wrapper` are not in the language: the operators `$` and
`$$` are the only tokens with a `$`, whatever stands next to it. *)
let test_wrapper_names () =
    let open Tlapm_lib__ in
    let pieces = [|
        "$"; "$$"; "EnabledWrapper"; "CdotWrapper"; "_"; "!"; "<1>"; "<1>$";
        "WF_"; "SF_"; "x"; "1"; "."; " "; "("; ")"; "\\"; "#"; "'"; "~"; "+" |] in
    let st = Random.State.make [| 1 |] in
    let sequences = ref 0 in
    for _ = 1 to 20000 do
        let text = String.concat "" (List.init 8 (fun _ ->
            pieces.(Random.State.int st (Array.length pieces)))) in
        match Pars.LazyList.fold_left (fun tokens token -> token :: tokens) []
                (fst (Alexer.lex_string text)) with
        | exception _ -> ()  (* not a sequence of tokens *)
        | tokens ->
            incr sequences;
            check "tokens" text true (List.for_all (fun token ->
                match token.Tla_parser.Token.form with
                | ID name | ST (_, name, _) | KWD name | PUNCT name ->
                    not (String.contains name '$')
                | OP name ->
                    not (String.contains name '$') || name = "$" || name = "$$"
                | BOF | NUM _ | STR _ -> true) tokens)
    done;
    (* otherwise the test says nothing *)
    check "tokens" "number of sequences" true (!sequences > 1000);
    List.iter (fun name -> check "tokens" name true (String.contains name '$'))
        [Expr.Wrapper.enabled_name; Expr.Wrapper.cdot_name]

(* `Expr.Levels.newcache`: a reference to a definition keeps the level that is
computed for it. *)
let test_stored_levels () =
    let definition e =
        noprops (Defn (noprops (Operator (noprops "A", e)),
            User, Visible, Local)) in
    let constant = noprops
        (Fresh (noprops "a", Shape_expr, Constant, Unbounded)) in
    let variable = noprops (Flex (noprops "a")) in
    let previous = definition (noprops (Ix 1)) in
    let reference = Expr.Levels.newcache (noprops (Ix 1)) in
    let level hyps = Expr.Levels.level_of (Deque.of_list hyps) reference in
    Expr.Levels.releasing_contexts (fun () ->
        for _ = 1 to 2 do
            (* the definition is the same, what it refers to is not *)
            check "stored level" "constant" true
                (level [constant; previous] = 0);
            check "stored level" "variable" true
                (level [variable; previous] = 1);
            (* the reference is the same, the definition is not *)
            check "stored level" "other definition" true
                (level [variable; definition (noprops (Num ("1", "")))] = 0)
        done);
    (* The level of each definition is computed once, not once for each way to
    reach it: 2^60 for the first one. *)
    let depth = 60 in
    let chain operands = declarations ^ "D0 == x\n" ^ String.concat "\n"
        (List.init depth (fun k ->
            Printf.sprintf "D%d == %s" (k + 1)
                (operands (Printf.sprintf "D%d" k)))) in
    List.iter (fun (name, operands) ->
        let (cx, e) =
            body (context (chain operands)) (Printf.sprintf "D%d" depth) in
        let e = Expr.Levels.rm_expr_level cx e in
        check "chain" name true (Expr.Levels.level_of cx e = 1)) [
        ("operator", (fun d -> Printf.sprintf "<<%s, %s>>" d d));
        ("quantifier", (fun d ->
            Printf.sprintf "\\E b \\in S : %s = %s" d d))];
    (* The reference does not keep the context alive. *)
    let contexts = Weak.create 2 in
    let compute slot =
        let h = definition (noprops (Num ("1", ""))) in
        Weak.set contexts slot (Some h);
        ignore (level [h]) in
    Sys.opaque_identity compute 0;
    Gc.full_major ();
    check "stored context" "kept to be used again" true
        (Weak.check contexts 0);
    Expr.Levels.releasing_contexts (fun () -> Sys.opaque_identity compute 1);
    Gc.full_major ();
    check "stored context" "released" false
        (Weak.check contexts 0 || Weak.check contexts 1);
    ignore (Sys.opaque_identity reference)

(* A parameter with the name of a bound identifier is printed with another name, in
the head too. *)
let test_printed_parameters () =
    let cx = context (declarations ^ "Ap(G(_)) == G(S)\n" ^
        "D == \\A b \\in S : Ap(LAMBDA b : b = c)\n" ^
        "E == \\A b \\in S : LET H(b, G(_)) == G(b) IN H(b, F)") in
    let shown name =
        let (cx, e) = body cx name in
        String.concat " " (List.filter ((<>) "") (String.split_on_char ' '
            (String.map (fun c -> if c = '\n' then ' ' else c)
                (Expr.Fmt.string_of_expr cx e)))) in
    let check_shown name expected =
        let actual = shown name in
        if actual <> expected then
            Printf.printf "%s is printed as %s\n" name actual;
        check "printed parameters" name true (actual = expected) in
    check_shown "D" "\\A b \\in S : Ap(LAMBDA b_1 : b_1 = c)";
    check_shown "E" 
        "\\A b \\in S : LET H(b_1, G(_)) == G(b_1) IN H(b, F)"

let () =
    test_rigid ();
    test_stored_levels ();
    test_wrapper_names ();
    test_parameters ();
    test_leibniz ();
    test_evaluation ();
    test_level_comparison ();
    test_printed_parameters ();
    Printf.printf "%d checks, %d wrong\n" !count !failures;
    if !failures > 0 then exit 1
