(* Table tests of the rules for \EE and \AA: the translation of each construct,
the constructs that are refused, the verdicts and the messages. *)
open Tlapm_lib
module Deque = Util.Deque
open Property
open Expr.Ee_checker.Ee_checker
open Expr.T
module B = Builtin
module C = Expr.Ee_checker.Ee_checker
module T = Expr.Ee_translate
module Rule = Expr.Tquant

let failures = ref 0 and count = ref 0
let report name ok =
    incr count;
    if not ok then (incr failures; Printf.printf "FAILED  %s\n" name)


(****************************************************************************)
(* Expressions                                                              *)
(****************************************************************************)

let hint s: Util.hint = noprops s
let ix n = noprops (Ix n)
let internal b = noprops (Internal b)
let app b es = noprops (Apply (internal b, es))
let call f es = noprops (Apply (f, es))
let str s = noprops (String s)
let num s = noprops (Num (s, ""))
let true_ = internal B.TRUE and false_ = internal B.FALSE
let equal a b = app B.Eq [a; b]
let differ a b = app B.Neq [a; b]
let conj_ a b = app B.Conj [a; b]
let implies a b = app B.Implies [a; b]
let neg a = app B.Neg [a]
let prime a = app B.Prime [a]
let box a = app (B.Box true) [a]
let enabled a = app B.ENABLED [a]
let square a v = noprops (Tsub (Box, a, v))
let angle a v = noprops (Tsub (Dia, a, v))
let tuple es = noprops (Tuple es)
let lambda xs e = noprops (Lambda (List.map (fun x -> (hint x, Shape_expr)) xs, e))
let exists_ xs e = noprops (Tquant (Exists, List.map hint xs, e))
let forall_ xs e = noprops (Tquant (Forall, List.map hint xs, e))
let bound x dom = (hint x, Constant, dom)
let list b es = noprops (List (b, es))

let flex x = noprops (Flex (hint x))
let fresh ?(k=Constant) ?(shape=Shape_expr) ?(dom=Unbounded) x =
    noprops (Fresh (hint x, shape, k, dom))
let define ?(vis=Visible) x e =
    noprops (Defn (noprops (Operator (hint x, e)), User, vis, Local))
let fact ?(vis=Visible) e = noprops (Fact (e, vis, NotSet))
let proved h = Expr.Provenance.mark_derived h
let sequent hs e = noprops (Sequent { context = Deque.of_list hs ; active = e })


(****************************************************************************)
(* Translation                                                              *)
(****************************************************************************)

(* VARIABLES x, y; CONSTANTS c, Op(_); STATE s; ACTION a; TEMPORAL t;
hidden: D(p) == p' = y; the operator f(p, q) == p; R recursive; ACTION A1(_) *)
let context = [
    flex "x"; flex "y"; fresh "c"; fresh ~shape:(Shape_op 1) "Op";
    fresh ~k:State "s"; fresh ~k:Action "a"; fresh ~k:Temporal "t";
    define ~vis:Hidden "D" (lambda ["p"] (equal (prime (ix 1)) (ix 7)));
    define "f" (lambda ["p"; "q"] (ix 2));
    noprops (Defn (noprops (Recursive (hint "R", Shape_expr)), User, Visible, Local));
    fresh ~k:Action ~shape:(Shape_op 1) "A1"; fresh ~k:Unknown "u" ]

let size = List.length context
let at p = ix (size - p)
let x = at 0 and y = at 1 and c = at 2 and op = at 3 and s = at 4 and a = at 5
and t = at 6 and d = at 7 and f = at 8 and r = at 9 and a1 = at 10 and u = at 11
let under n e = Expr.Subst.app_expr (Expr.Subst.shift n) e

let goal e =
    match T.view { context = Deque.of_list context ; active = e } with
    | v -> Ok v.goal
    | exception T.Refuse msg -> Error msg

let nat = T.nat
let vx = TVar (nat 1) and vy = TVar (nat 0)
let name s = Name (T.Symbol.name s)
let symbol s es = TOp (name s, es)
let cc = symbol (Declared (2, "c")) []

let is what e expected = report ("translation of " ^ what) (goal e = Ok expected)
let same what e e' =
    report ("one translation of " ^ what)
        (goal e = goal e' && Result.is_ok (goal e))
let distinct what es =
    let all = List.map goal es in
    report ("different translations of " ^ what)
        (List.for_all Result.is_ok all
            && List.length (List.sort_uniq compare all) = List.length es)

let contains msg sub =
    let n = String.length msg and k = String.length sub in
    let rec go i = i + k <= n && (String.sub msg i k = sub || go (i + 1)) in
    go 0

(* line breaks in a message do not matter *)
let words s = String.concat " " (List.filter (( <> ) "")
    (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) s)))

let refused what e why =
    report ("refusal of " ^ what) (match goal e with
        | Ok _ -> false
        | Error msg -> contains (words msg) why)

let () =
    let set = noprops (SetEnum [x]) in
    let plus = app B.Plus [ix 1; ix 2] in
    is "variables" (tuple [x; y]) (TOp (Tuple, [vx; vy]));
    is "a constant" c cc;
    is "a declared operator" (call op [x])
        (symbol (Declared (3, "Op")) [vx]);
    is "a STATE parameter" s (TParam (PState, nat 0, nat 4));
    is "a TEMPORAL parameter under \\EE" (exists_ ["h"] (under 1 t))
        (TEE (TParam (PTemporal, nat 1, nat 6)));
    is "a hidden definition" (call d [x]) (TEq (TPrime vx, vy));
    is "a definition under a binder" (exists_ ["h"] (call (under 1 d) [ix 1]))
        (TEE (TEq (TPrime (TVar (nat 0)), TVar (nat 1))));
    is "an operator with two parameters" (call f [y; x]) vy;
    is "\\EE h, k" (exists_ ["h"; "k"] (equal (ix 2) (under 2 x)))
        (TEE (TEE (TEq (TVar (nat 1), TVar (nat 3)))));
    is "\\AA" (forall_ ["h"] (ix 1)) (mk_AA (TVar (nat 0)));
    is "\\A i, j \\in S" (noprops (Quant (Forall,
            [bound "i" (Domain set); bound "j" Ditto], plus)))
        (TBind (name (Forall [true; true]), nat 2,
            [TOp (Enum, [vx]); TOp (Enum, [vx])],
            TOp (Plus, [TRigid (nat 0); TRigid (nat 1)])));
    let two q = List.map (fun d -> bound "i" (Domain d)) [under q x; under q y] in
    is "\\EE h : \\E i \\in x, j \\in y : h = i" (exists_ ["h"] (noprops (Quant
            (Exists, two 1, equal (ix 3) (ix 2)))))
        (TEE (TBind (name (Exists [true; true]), nat 2,
            [TVar (nat 2); TVar (nat 1)],
            TEq (TVar (nat 0), TRigid (nat 1)))));
    is "f[a, b]" (noprops (FcnApp (x, [y; c])))
        (TOp (Apply, [vx; TOp (Tuple, [vy; cc])]));
    is "WF" (noprops (Fair (Weak, x, prime y))) (mk_WF vx (TPrime vy));
    is "SF" (noprops (Fair (Strong, x, prime y))) (mk_SF vx (TPrime vy));
    is "UNCHANGED" (app B.UNCHANGED [x]) (TEq (TPrime vx, vx));
    is "a string" (str "0") (symbol (String "0") []);
    is "ASSUME NEW k \\in {x}, k PROVE k"
        (sequent [fresh ~dom:(Bounded (set, Hidden)) "k"; fact ~vis:Hidden (ix 1)]
            (ix 2))
        (TBind (name (Forall [true]), nat 1, [TOp (Enum, [vx])],
            TImp (TRigid (nat 0), TRigid (nat 0))));
    is "ENABLED of an instantiated module"
        (Expr.Wrapper.make ~enabled:true [(hint "x1", Shape_expr)]
            (equal (ix 1) (under 1 x)))
        (TBind (name (Exists [false]), nat 1, [],
            TEnabled (TEq (TRigid (nat 0), vx))));

    same "[]([A]_v) and [][A]_v"
        (box (noprops (Sub (Box, prime x, y)))) (square (prime x) y);
    same "<>(<<A>>_v) and <><<A>>_v"
        (app B.Diamond [noprops (Sub (Dia, prime x, y))]) (angle (prime x) y);
    same "<>(A /\\ v' # v) and <><<A>>_v"
        (app B.Diamond [conj_ x (neg (equal (prime y) y))]) (angle x y);
    same "conjunctions" (conj_ x (conj_ y c)) (list And [conj_ x y; c]);
    same "a conjunct that comes from an argument"
        (call (lambda ["p"] (conj_ (ix 1) (under 1 c))) [conj_ x y])
        (list And [x; y; c]);
    same "LET" (noprops (Let ([noprops (Operator (hint "n", prime x))],
        equal (ix 1) (under 1 y)))) (equal (prime x) y);
    same "an operator as an argument"
        (call (noprops (Lambda ([(hint "F", Shape_op 1); (hint "p", Shape_expr)],
            call (ix 2) [ix 1]))) [lambda ["q"] (prime (ix 1)); x]) (prime x);

    let field l v = (l, v) in
    let record fs = noprops (Record fs) and rect fs = noprops (Rect fs) in
    let except us = noprops (Except (x, us)) in
    let quant q ds = noprops (Quant (q, List.map (bound "i") ds, true_)) in
    distinct "expressions with the same text"
        [str "0"; num "0"; noprops (Num ("0", "0")); str "0.0"; str "00"; num "00";
         str "c"; c; str "constant 2 \"c\""];
    distinct "records, sets of records and functions" [
        record [field "a" x; field "b" y]; record [field "b" x; field "a" y];
        rect [field "a" x; field "b" y]; rect [field "b" x; field "a" y];
        record [field "a b" x]; record [field "a" x];
        noprops (Dot (x, "a")); noprops (Dot (x, "b"));
        noprops (FcnApp (x, [str "a"]));
        except [([Except_dot "a"], y)]; except [([Except_dot "b"], y)];
        except [([Except_apply x], y)]; except [([Except_apply x], y); ([], y)];
        except [([Except_dot "a"; Except_dot "b"], y)];
        except [([Except_dot "a\"\"b"], y)] ];
    distinct "binders" [
        quant Forall [No_domain]; quant Exists [No_domain];
        quant Forall [No_domain; No_domain]; quant Forall [Domain set];
        quant Forall [Domain set; No_domain]; quant Forall [No_domain; Domain set];
        noprops (Fcn ([bound "i" (Domain set)], true_));
        noprops (SetOf (true_, [bound "i" (Domain set)]));
        noprops (SetSt (hint "i", set, true_));
        noprops (Choose (hint "i", Some set, true_));
        noprops (Choose (hint "i", None, true_)) ];
    distinct "CASE" [
        noprops (Case ([(x, y)], None)); noprops (Case ([(x, y)], Some c));
        noprops (Case ([(x, y); (x, y)], None)) ];
    distinct "actions and temporal formulas" [
        noprops (Sub (Box, x, y)); noprops (Sub (Dia, x, y)); square x y;
        angle x y; app B.Diamond [conj_ x (differ (prime x) y)];
        noprops (Fair (Weak, x, y)); noprops (Fair (Strong, x, y));
        app B.Leadsto [x; y]; implies x (app B.Diamond [y]) ];
    let two = [x; y] in
    distinct "operators of two arguments" (List.map (fun b -> app b two) B.[
        Conj; Disj; Implies; Equiv; Eq; Neq; Mem; Notmem; Setminus; Cap; Cup;
        Subseteq; Plus; Minus; Times; Ratio; Quotient; Remainder; Exp; Lteq; Lt;
        Gteq; Gt; Divides; Range; BSeq; Cat; Append; SelectSeq ]
        @ [tuple two; noprops (SetEnum two); noprops (Product two);
            noprops (Arrow (x, y)); noprops (FcnApp (x, [y]))])

(* Every constructor that has no translation, or not everywhere *)
let () =
    refused "a prime under a prime" (prime (prime x)) "under a prime is not";
    refused "the prime of an ACTION parameter" (prime a) "under a prime is not";
    refused "a prime under a prime, in a definition" (prime (call d [x]))
        "under a prime is not a state function (it is an action)";
    refused "[] under ENABLED" (enabled (box x)) "ENABLED is not an action";
    refused "[][[]x]_y" (square (box x) y) "A in [A]_v is not an action";
    refused "[][A]_(y')" (square x (prime y)) "v in [A]_v is not a state";
    refused "<><<A>>_(y')" (angle x (prime y)) "v in <<A>>_v is not a state";
    refused "WF_(x')(A)" (noprops (Fair (Weak, prime x, y))) "subscript of WF";
    refused "WF_x([]y)" (noprops (Fair (Weak, x, box y))) "action of WF or SF";
    refused "a recursive operator" r "recursive operator R cannot be unfolded";
    refused "an ACTION parameter with arguments" (call a1 [x])
        "A1 is not a declared CONSTANT operator";
    refused "a parameter of unknown level" u "level of the identifier u";
    refused "a constant operator with two arguments" (call op [x; y])
        "with 1 parameter(s) is applied to 2";
    refused "a constant operator without argument" op "is applied to 0";
    refused "a defined operator with one argument" (call f [x])
        "wrong number of arguments";
    refused "an operator as a value" f "a LAMBDA expression is used as a value";
    refused "a variable with an argument" (call x [y]) "applied to arguments";
    refused "TRUE with an argument" (call true_ [x]) "TRUE is applied to 1";
    refused "= with three arguments" (app B.Eq [x; y; c]) "to 3 argument(s)";
    refused "a formula with an argument" (call (equal x y) [x])
        "an expression that is not an operator";
    refused "an unknown identifier" (noprops (Opaque "foo")) "identifier foo";
    refused "an unknown operator" (call (noprops (Opaque "Foo")) [x])
        "an unknown operator";
    refused "\\cdot" (app B.Cdot [x; y]) "composition of actions";
    refused "\\cdot of an instantiated module"
        (Expr.Wrapper.make ~enabled:false [(hint "x1", Shape_expr)] (ix 1))
        "composition of actions";
    let wrapper body =
        Expr.Wrapper.make ~enabled:true [(hint "x1", Shape_expr)] body in
    refused "a prime in ENABLED of an instantiated module"
        (wrapper (conj_ (equal (ix 1) (under 1 x)) (prime (under 1 y))))
        "contains a prime of an argument";
    refused "ENABLED of an instantiated module, of a temporal formula"
        (wrapper (box (ix 1))) "contains a prime of an argument";
    let mark e = app B.Unprimable [e] in
    refused "a witness of WITNESS that is a state function" (mark x) "WITNESS";
    refused "a witness of WITNESS that is an action" (mark (prime x)) "WITNESS";
    is "a constant witness of WITNESS" (mark c) cc;
    List.iter (fun b ->
        refused (B.builtin_to_string b) (app b [x]) "is not supported") B.[
        StrongPrime; Actplus; Box false; Irregular; OneArg; Extend; Print;
        PrintT; Assert; JavaTime; TLCGet; TLCSet; Permutations; SortSeq;
        RandomElement; Any; ToString ];
    let hints = [hint "i"; hint "j"] in
    let tuples = "tuple declarations are not supported" in
    refused "\\E <<i, j>> \\in x" (noprops (QuantTuply (Exists,
        [Bound_names hints, Domain x], ix 1))) tuples;
    refused "CHOOSE <<i, j>>" (noprops (ChooseTuply (hints, Some x, ix 1))) tuples;
    refused "{<<i, j>> \\in x : i}" (noprops (SetStTuply (hints, x, ix 1))) tuples;
    refused "{i : <<i, j>> \\in x}" (noprops (SetOfTuply (ix 1,
        [Bound_names hints, Domain x]))) tuples;
    refused "[<<i, j>> \\in x |-> i]" (noprops (FcnTuply (
        [Bound_names hints, Domain x], ix 1))) tuples;
    refused "@" (noprops (At true)) "symbol @";
    refused "F!1" (noprops (Bang (x, [Sel_num 1]))) "subexpression references";
    refused "a first bound that is Ditto" (noprops (Quant (Forall,
        [bound "i" Ditto], ix 1))) "malformed list of bounds";
    refused "f[]" (noprops (FcnApp (x, []))) "applied to no arguments";
    refused "ASSUME NEW VARIABLE z PROVE z" (sequent [flex "z"] (ix 1))
        "a nested ASSUME declares the variable z";
    refused "ASSUME NEW STATE z PROVE z" (sequent [fresh ~k:State "z"] (ix 1))
        "z, which is not a constant";
    refused "ASSUME NEW F(_) PROVE TRUE"
        (sequent [fresh ~shape:(Shape_op 1) "F"] true_) "F, which is not a constant";
    refused "an index out of bounds" (ix (size + 1)) "index out of bounds"


(****************************************************************************)
(* Contents of the context                                                  *)
(****************************************************************************)

let contents hs = (T.view { context = Deque.of_list hs ; active = true_ }).contents
let sent hs =
    let Obligation (hyps, _) =
        T.obligation (T.view { context = Deque.of_list hs ; active = true_ }) in
    hyps

let () =
    let v0 = TVar (nat 0) in
    let about_variable = sequent [flex "h"; fact (ix 1)] (ix 3) in
    let derived_fact = Derived ([], nat 1, [v0], TVar (nat 1)) in
    (* the number of an unknown formula is not a position of the context *)
    let unknown size p = Assumed (false, TParam (PTemporal, nat 0, nat (size + p))) in
    report "a hidden assumption is sent"
        (sent [flex "x"; fact ~vis:Hidden (ix 1)] = [Assumed (false, v0)]);
    report "a hidden proved fact is not sent"
        (sent [flex "x"; proved (fact ~vis:Hidden (ix 1))] = []);
    report "a proved fact about a variable"
        (sent [flex "x"; proved (fact about_variable)] = [derived_fact]);
    report "an assumed ASSUME NEW VARIABLE is an unknown assumption"
        (sent [flex "x"; fact about_variable] = [unknown 2 1]);
    report "an unknown domain is not the parameter that it bounds"
        (sent [flex "x"; fresh ~k:State ~dom:(Bounded (
            app B.Cdot [ix 1; ix 1], Visible)) "s"; fact (ix 1)]
        = [unknown 3 1; Assumed (true, TParam (PState, nat 0, nat 1))]);
    report "with an unknown assumption, facts about variables are not sent"
        (sent [flex "x"; fact ~vis:Hidden (app B.Cdot [ix 1; ix 1]);
            proved (fact (Expr.Subst.app_expr (Expr.Subst.shift 1) about_variable));
            proved (fact (ix 3))]
        = [unknown 4 1; Derived ([], nat 0, [], v0)]);
    report "a domain is an assumption" (List.for_all (fun vis ->
        sent [flex "x"; fresh ~dom:(Bounded (noprops (SetEnum [ix 1]), vis)) "c"]
        = [Assumed (vis = Visible, TOp (In,
            [symbol (Declared (1, "c")) []; TOp (Enum, [v0])]))])
        [Visible; Hidden]);
    report "a premise comes before the variable"
        (sent [flex "x"; proved (fact
            (sequent [fact (ix 1); flex "h"; fact (ix 3)] (ix 2)))]
        = [Derived ([v0], nat 1, [TVar (nat 1)], v0)]);
    report "a constant before the variable is refused"
        (match contents [proved (fact (sequent [fresh "n"; flex "h"] true_))] with
            | [| Omitted (_, Some why) |] -> contains why "it declares n before"
            | _ -> false);
    (* a definition with a name that is reserved *)
    let dummy = noprops (Lambda ([(hint "Op", Shape_op 1)], false_)) in
    let unfolds name =
        match T.view { context = Deque.of_list [define name dummy] ;
                active = call (ix 1) [lambda ["a"] (ix 1)] } with
        | _ -> true
        | exception T.Refuse _ -> false in
    report "names of ENABLED and \\cdot of instantiated modules are reserved"
        (not (List.exists unfolds [
            "EnabledWrapper"; "CdotWrapper"; "R!EnabledWrapper";
            "R!I!EnabledWrapper"; "T!M!CdotWrapper"; Expr.Wrapper.enabled_name;
            "R!" ^ Expr.Wrapper.cdot_name ])
        && List.for_all unfolds
            ["Wrapper"; "R!MyEnabledWrapper"; "EnabledWrapper!Op"])


(****************************************************************************)
(* Verdicts and messages                                                    *)
(****************************************************************************)

(* The formulas of [facts] and [goal] are all in the scope of [declarations] *)
let check rule declarations facts goal =
    let shift k e = Expr.Subst.app_expr (Expr.Subst.shift k) e in
    let facts = List.mapi (fun k h -> match h.core with
        | Fact (e, vis, time) -> { h with core = Fact (shift k e, vis, time) }
        | _ -> h) facts in
    Rule.check rule { context = Deque.of_list (declarations @ facts) ;
        active = shift (List.length facts) goal }

let accepts what rule declarations facts goal =
    report what (match check rule declarations facts goal with
        | Rule.Accepted _ -> true
        | Refused msg -> Printf.printf "%s\n" msg; false)

let rejects what rule declarations facts goal parts =
    report what (match check rule declarations facts goal with
        | Rule.Accepted how -> Printf.printf "accepted: %s\n" how; false
        | Refused msg ->
            let msg = words msg in
            let missing = List.filter (fun p -> not (contains msg p)) parts in
            List.iter (Printf.printf "not in the message: %s\n") missing;
            if missing <> [] then Printf.printf "%s\n" msg;
            missing = [])

let () =
    let open Method in
    (* VARIABLES x, v *)
    let xv = [flex "x"; flex "v"] in
    let x = ix 2 and v = ix 1 and zero = num "0" in
    let is_zero e = box (equal e zero) in
    let a = is_zero v and b = is_zero x in
    let instance = box (equal v x) in
    let body = box (equal (ix 1) (ix 3)) in
    let some = exists_ ["h"] body and all = forall_ ["h"] body in
    let f e = proved (fact e) in
    accepts "EEIntro" EEIntro xv [f instance] some;
    accepts "EEIntro, state function" EEIntro xv
        [f (box (equal (tuple [v; zero]) x))] some;
    accepts "EEIntro, assumption" EEIntro xv [fact instance] some;
    accepts "EEIntro, implications" EEIntro xv
        [f (implies a b); f (implies b instance)] (implies a some);
    accepts "AAElim" AAElim xv [f all] instance;
    accepts "AAElim, implications" AAElim xv
        [f a; f (implies (conj_ a b) all)] (implies b instance);
    rejects "EEIntro without a fact" EEIntro xv [f (implies a instance)] some
        ["The rule EEIntro does not apply";
         "no declared variable or other state function was found"];
    rejects "EEIntro, circular implication" EEIntro xv
        [f (implies instance instance)] some [];
    rejects "EEIntro, hidden fact" EEIntro xv [proved (fact ~vis:Hidden instance)]
        some [];
    rejects "EEIntro, goal without \\EE" EEIntro xv [f instance] instance
        ["is not of the form \\EE x : F"];
    rejects "AAElim without \\AA" AAElim xv [f instance] instance
        ["there is no usable fact of the form \\AA x : F"];
    rejects "AAElim, another instance" AAElim xv [f all] a
        ["is not an instance of the body of \\AA h : [](h = x)"];
    rejects "AAElim, action" AAElim xv [f all] (box (equal (prime v) x))
        ["the witness h <- v' must be a state function"];

    (* [](h = x) => []TRUE, from the fact with a hypothesis or an implication *)
    let from hs c = f (sequent (flex "h" :: hs) c) in
    let g = is_zero (tuple [x; v]) and up k = Expr.Subst.app_expr (Expr.Subst.shift k) in
    accepts "EEElim" EEElim xv [from [fact body] (up 2 g)] (implies some g);
    accepts "EEElim, implication" EEElim xv [from [] (implies body (up 1 g))]
        (implies some g);
    accepts "AAIntro" AAIntro xv [from [] body] all;
    rejects "EEElim, assumption" EEElim xv
        [fact (sequent [flex "h"; fact body] (up 2 g))] (implies some g)
        ["it is an assumption, not a proved step or a theorem"];
    rejects "AAIntro, assumption" AAIntro xv [fact (sequent [flex "h"] body)] all
        ["it is an assumption, not a proved step or a theorem"];
    rejects "EEElim, conclusion about the variable" EEElim xv
        [from [fact body] (box (equal (ix 2) (ix 2)))] (implies some g)
        ["mentions its variables"];
    rejects "EEElim, another hypothesis" EEElim xv
        [from [fact (is_zero (ix 1))] (up 2 g)] (implies some g)
        ["the hypothesis [](h = 0) of the fact is neither a conjunct"];
    rejects "EEElim, goal that is an action" EEElim xv
        [from [fact body] (up 2 (equal (prime v) v))]
        (implies some (equal (prime v) v)) ["it is an action-level formula"];
    rejects "AAIntro, number of variables" AAIntro xv [from [] body]
        (forall_ ["h"; "k"] (box (equal (ix 2) (ix 4))))
        ["it declares 1 variable(s), the goal binds 2"];

    (* assumptions of the context *)
    let action = equal (prime v) v in
    List.iter (fun vis ->
        let kind = if vis = Visible then "usable" else "hidden" in
        let with_assumption e = [fact ~vis e; from [] body] in
        rejects ("AAIntro, action-level assumption, " ^ kind) AAIntro xv
            (with_assumption action) all
            ["the " ^ kind ^ " assumption v' = v which is not invariant under \
              stuttering: it is an action-level formula"];
        rejects ("AAIntro, assumption that is not known, " ^ kind) AAIntro xv
            (with_assumption (app B.Cdot [v; v])) all
            ["the " ^ kind ^ " assumption v \\cdot v which cannot be analysed"];
        accepts ("AAIntro, invariant assumption, " ^ kind) AAIntro xv
            (with_assumption (square action v)) all)
        [Visible; Hidden];
    let bad = exists_ ["q"] (differ (prime (ix 1)) (ix 1)) in
    List.iter (fun (kind, dom, ok) ->
        let declarations = [fresh ~k:kind ~dom:(Bounded (dom, Visible)) "c";
            flex "x"; flex "v"] in
        let what = "AAIntro, domain of a declaration" in
        if ok then accepts what AAIntro declarations [from [] body] all
        else rejects what AAIntro declarations [from [] body] all
            ["of the declaration of c in the context is an assumption"])
        [(Constant, true_, true); (State, true_, true);
         (Action, true_, false); (Temporal, true_, false);
         (Constant, noprops (SetEnum [bad]), false)];
    rejects "a tuple declaration" AAIntro
        (noprops (FreshTuply ([hint "c"; hint "d"], Bounded (true_, Visible))) :: xv)
        [from [] body] all ["the context contains the tuple declaration <<c, d>>"];
    rejects "an ill-formed body" AAIntro xv
        [from [] (equal (prime (ix 1)) (ix 1))]
        (forall_ ["h"] (equal (prime (ix 1)) (ix 1)))
        ["the body of the temporal quantifier"; "is not invariant"];

    (* the hypothesis before the variables of a fact *)
    let leading = f (sequent [fact a; flex "h"; fact (box (equal (ix 1) (ix 4)))]
        (box (equal (ix 5) zero))) in
    accepts "EEElim, usable premise" EEElim xv [fact a; leading] (implies some b);
    accepts "EEElim, premise that is an antecedent" EEElim xv [leading]
        (implies (conj_ a some) b);
    rejects "EEElim, hidden premise" EEElim xv [fact ~vis:Hidden a; leading]
        (implies some b) ["its hypothesis [](v = 0), which comes before the \
        declaration of its variables, is not a usable fact"];

    (* ENABLED: \EE h : [](ENABLED (h' # x')) *)
    let differs h x = box (enabled (differ (prime h) (prime x))) in
    let enabled_goal = exists_ ["h"] (differs (ix 1) (ix 3)) in
    accepts "EEIntro, witness under ENABLED" EEIntro xv [f (differs v x)] enabled_goal;
    rejects "EEIntro, witness captured by ENABLED" EEIntro xv [f (differs x x)]
        enabled_goal ["a bound variable is primed inside an ENABLED formula"];
    rejects "EEIntro, constant witness under ENABLED" EEIntro xv
        [f (box (enabled (differ (prime zero) (prime x))))]
        enabled_goal ["a bound variable is primed inside an ENABLED formula"];

    rejects "EETrace, another formula" EETrace xv [] all
        ["is not the formula TRACE, which is \\AA v : \\EE h, t"];
    rejects "EEInsert, another formula" EEInsert xv [] all
        ["is not the formula INSERT, which is \\AA v, k :"];

    (* D0 == <<v, v>>, D1 == <<D0, D0>>, ..., D39 *)
    let pair = tuple [ix 1; ix 1] in
    let definitions = List.init 40 (fun i -> define (Printf.sprintf "D%d" i) pair) in
    rejects "a formula that is too large" AAIntro (xv @ definitions) []
        (forall_ ["h"] (equal (ix 1) (ix 2)))
        ["too large after expanding all definitions"];

    (* the verdict is part of the fingerprint *)
    let fingerprint facts goal =
        Property.get (Rule.with_fingerprint EEIntro (noprops {
            context = Deque.of_list (xv @ facts) ; active = goal }))
            Rule.fingerprint in
    report "fingerprints" (fingerprint [f instance] (up 1 some) = "EEIntro accepted"
        && fingerprint [] some = "EEIntro refused")


let () =
    Printf.printf "%d tests, %d failures\n" !count !failures;
    if !failures > 0 then exit 1
