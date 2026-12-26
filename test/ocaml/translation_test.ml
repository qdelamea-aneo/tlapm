(* Tests of the translation of obligations for the verified checker of the
rules for \EE and \AA (`Ee_translate`).

  1. In a random model, each hypothesis and the goal of a random obligation
     has the same value as its translation.
  2. If the checker accepts an obligation, its goal is true in the model if
     the assumptions are.

usage: translation_test.exe [number of cases] [seed] [names of properties]
The names are separated by `;`. With VERBOSE set, the reasons why cases are
skipped are printed. *)
open Tlapm_lib
module Deque = Util.Deque
open Property
open Expr.T
open Semantics

module B = Builtin
module T = Expr.Ee_translate
module C = Expr.Ee_checker.Ee_checker

let hint s: Util.hint = noprops s
let choose st xs = List.nth xs (Random.State.int st (List.length xs))
let bool st = Random.State.bool st


(****************************************************************************)
(* Models                                                                   *)
(****************************************************************************)

let hash x = Hashtbl.hash_param 200 200 x
let any x = List.nth universe (hash x mod List.length universe)

(* Some behaviors with a new variable, the same for the same behavior *)
let some_variants seed w =
    let st = Random.State.make [| seed; hash w |] in
    List.init 3 (fun _ ->
        let w = if Array.length (Semantics.states w) >= 3 then w
            else choose st (w :: stuttering w) in
        let w = if bool st then unroll w else w in
        map_states (fun w -> current w @ [choose st universe]) w)

let random_interpretation st =
    let seed = Random.State.bits st in
    { interpretation with
        unspecified = Some (fun name args -> any (seed, name, args)) ;
        variants = some_variants seed ;
        hidden = true ;
        choose = fun vs -> match vs with
            | [] -> any (seed, "CHOOSE")
            | _ -> List.nth vs (hash (seed, vs) mod List.length vs) }

(* The meaning of a declaration; [width]: number of variables before it *)
let random_meaning st (h : hyp) ~width =
    let seed = Random.State.bits st in
    let state w = List.filteri (fun k _ -> k < width) (current w) in
    match h.core with
    | Flex _ -> variable width
    | Fresh (_, Shape_expr, Constant, _) -> constant (choose st universe)
    | Fresh (_, Shape_op _, _, _) ->
        Meaning (fun args w ->
            any (seed, List.map (fun (Meaning f) -> f [] w) args))
    | Fresh (_, Shape_expr, State, _) ->
        Meaning (fun _ w -> any (seed, state w))
    | Fresh (_, Shape_expr, Action, _) ->
        Meaning (fun _ w -> any (seed, state w, state (next w)))
    | Fresh (_, Shape_expr, (Temporal | Unknown), _) ->
        Meaning (fun _ w -> any (seed, List.map state (suffixes w)))
    | Fact _ | Defn _ | FreshTuply _ ->
        Meaning (fun _ -> raise (Unsupported "not a declaration"))

let random_point st ~width =
    let n = 1 + Random.State.int st 2 in
    let states = Array.init n (fun _ ->
        List.init width (fun _ -> choose st universe)) in
    world states (Random.State.int st n) 0

let hypotheses sq = Array.of_list (Deque.to_list sq.context)

type model = {
    terms : Terms.model ;
    variables : int list ;  (* for the terms: innermost first *)
    environments : environment array ;
        (* the environment of the hypothesis at each position; the last one
        is for the goal *)
    point : world ;
}

let random_model st sq =
    let hs = hypotheses sq in
    let i = random_interpretation st in
    let width = ref 0 in
    let env = ref [] in
    let environments = Array.make (Array.length hs + 1) [] in
    let context = Array.mapi (fun p h ->
        let m = random_meaning st h ~width:!width in
        (match h.core with Flex _ -> incr width | _ -> ());
        env := (match h.core with
            | Defn (d, _, _, _) -> define i !env d
            | _ -> m) :: !env;
        environments.(p + 1) <- !env;
        (Expr.T.hyp_name h, m)) hs in
    { terms = { interpretation = i ; context } ; environments ;
      variables = List.init !width (fun k -> !width - 1 - k) ;
      point = random_point st ~width:!width }


(****************************************************************************)
(* Random obligations                                                       *)
(****************************************************************************)

let generate = Generate.expr

let random_definition st scope =
    let level = Random.State.int st 4 in
    let e = Generate.body st scope ~level ~depth:3 in
    (Defn (noprops (Operator (hint (choose st ["D"; "c"; "x"]), e)), User,
        (if bool st then Visible else Hidden), Local),
     Generate.definition scope e)

(* ASSUME Ps, NEW VARIABLE xs, Hs PROVE C *)
let random_sequent st scope =
    let fact scope =
        (noprops (Fact (generate st scope ~level:3 ~depth:2, Visible, NotSet)),
         None) in
    let variable _ =
        (noprops (Flex (hint (choose st ["v"; "x"]))), Some Generate.variable) in
    let add (hs, scope) make =
        let (h, id) = make scope in (h :: hs, id :: scope) in
    let some n make = List.init (Random.State.int st n) (fun _ -> make) in
    let (hs, scope) = List.fold_left add ([], scope)
        (some 2 fact @ (variable :: some 2 variable) @ some 3 fact) in
    noprops (Sequent { context = Deque.of_list (List.rev hs) ;
        active = generate st scope ~level:3 ~depth:2 })

let random_hypothesis st scope ~parameters =
    let open Generate in
    let operator = { constant with arity = 1 ; max_argument = 1 } in
    let name () = hint (choose st ["x"; "y"; "c"; "d"]) in
    let visibility () = if bool st then Visible else Hidden in
    let depth = 3 in
    match Random.State.int st (if parameters then 12 else 9) with
    | 0 -> (Flex (name ()), Some variable)
    | 1 -> (Fresh (name (), Shape_expr, Constant, Unbounded), Some constant)
    | 2 ->
        let domain = expr st scope ~level:(Random.State.int st 3) ~depth in
        (Fresh (name (), Shape_expr, Constant,
            Bounded (domain, visibility ())), Some constant)
    | 3 -> (Fresh (name (), Shape_op 1, Constant, Unbounded), Some operator)
    | 4 | 5 ->
        let (d, id) = random_definition st scope in (d, Some id)
    | 6 | 7 ->
        (Fact (expr st scope ~level:3 ~depth, visibility (), NotSet), None)
    | 8 ->
        let e = if bool st then random_sequent st scope
            else expr st scope ~level:3 ~depth in
        ((Expr.Provenance.mark_derived
            (noprops (Fact (e, visibility (), NotSet)))).core, None)
    | 9 -> (Fresh (name (), Shape_expr, State, Unbounded), Some variable)
    | 10 ->
        (Fresh (name (), Shape_expr, Action, Unbounded),
         Some { variable with level = 2 })
    | _ ->
        (Fresh (name (), Shape_expr, Temporal, Unbounded),
         Some { variable with level = 3 })

let random_obligation st =
    let rec go hs scope = function
        | 0 ->
            { context = Deque.of_list (List.rev hs) ;
              active = generate st scope ~level:3 ~depth:4 }
        | n ->
            let (h, id) = random_hypothesis st scope ~parameters:true in
            (* the property `derived` is on the hypothesis *)
            let h = match h with
                | Fact (e, _, _) when n mod 2 = 0
                        || (match e.core with Sequent _ -> true | _ -> false) ->
                    Expr.Provenance.mark_derived (noprops h)
                | _ -> noprops h in
            go (h :: hs) (id :: scope) (n - 1) in
    go [noprops (Flex (hint "x"))] [Some Generate.variable]
        (Random.State.int st 8)


(****************************************************************************)
(* The value of the translation                                             *)
(****************************************************************************)

(* Short temporal formulas, with little else than the constructs whose
translation is not the same construct. The variables are known by the number of
those that are declared before them; [n]: the number of variables in scope. *)
let internal b = noprops (Internal b)
let app b es = noprops (Apply (internal b, es))
let ix n = noprops (Ix n)

let rec temporal st n ~depth =
    let variable () = ix (1 + Random.State.int st n) in
    let state () = match Random.State.int st 4 with
        | 0 -> app B.Neg [variable ()]
        | 1 -> app B.Eq [variable (); variable ()]
        | _ -> variable () in
    let action () = match Random.State.int st 4 with
        | 0 -> state ()
        | 1 -> app B.Neq [app B.Prime [variable ()]; variable ()]
        | 2 -> app B.Conj [state (); app B.Prime [state ()]]
        | _ -> app B.Eq [app B.Prime [variable ()]; variable ()] in
    let sub () =
        if depth = 0 then state () else temporal st n ~depth:(depth - 1) in
    let fair k = noprops (Fair (k, variable (), action ())) in
    match Random.State.int st 14 with
    | 0 | 1 -> fair Weak
    | 2 | 3 -> fair Strong
    | 4 -> noprops (Tsub (Box, action (), variable ()))
    | 5 -> noprops (Tsub (Dia, action (), variable ()))
    | 6 ->
        (* <><<A>>_v, or almost *)
        let v = variable () in
        let w = if bool st then v else variable () in
        let changes = if bool st
            then app B.Neq [app B.Prime [v]; w]
            else app B.Neg [app B.Eq [app B.Prime [v]; w]] in
        app B.Diamond [app B.Conj [action (); changes]]
    | 7 -> app B.Leadsto [sub (); sub ()]
    | 8 ->
        (* an operator with two parameters, and arguments from this scope *)
        let body = temporal st 2 ~depth:0 in
        noprops (Apply (noprops (Lambda (List.map (fun x ->
            (hint x, Shape_expr)) ["p"; "q"], body)), [state (); state ()]))
    | 9 ->
        noprops (Quant ((if bool st then Forall else Exists), [
            (hint "b", Constant, Domain (noprops (SetEnum [state (); state ()])));
            (hint "d", Constant, Ditto)],
            app B.Equiv [ix (1 + Random.State.int st 2);
                Expr.Subst.app_expr (Expr.Subst.shift 2) (state ())]))
    | 10 | 11 ->
        let k = 1 + Random.State.int st 2 in
        noprops (Tquant ((if bool st then Forall else Exists),
            List.init k (fun _ -> hint "v"),
            temporal st (n + k) ~depth:(max 0 (depth - 1))))
    | _ ->
        app (choose st [B.Conj; B.Disj; B.Implies]) [sub (); sub ()]

let temporal_obligation st =
    let flex x = noprops (Flex (hint x)) in
    let fact e = noprops (Fact (e, Visible, NotSet)) in
    let sequent =
        let premise = temporal st 2 ~depth:0 in
        noprops (Sequent {
            context = Deque.of_list [fact premise; flex "v"; flex "w";
                fact (ix (choose st [1; 2]))] ;
            active = app B.Implies [
                app B.Eq [ix (choose st [2; 3; 5; 6]); ix (choose st [2; 3])];
                app B.Prime [ix (choose st [2; 3])]] }) in
    { context = Deque.of_list [flex "x"; flex "y";
        Expr.Provenance.mark_derived (fact sequent)] ;
      active = Expr.Subst.app_expr (Expr.Subst.shift 1)
        (temporal st 2 ~depth:2) }

type result = Same | Different of string | Refused of string

let show_sequent sq =
    Format.asprintf "%a" (fun ff sq ->
        ignore (Expr.Fmt.pp_print_sequent (Deque.empty, Ctx.dot) ff sq)) sq

let same_value obligation st =
    let sq = obligation st in
    let m = random_model st sq in
    let hs = hypotheses sq in
    let i = m.terms.interpretation in
    let w = m.point in
    let test () =
        let view = T.view sq in
        let differ what e t =
            raise (Terms.Wrong (Printf.sprintf "%s\n%s\n---- is translated to\n%s"
                what e t)) in
        let show p e =
            let cx = Deque.of_list (List.filteri (fun q _ -> q < p)
                (Array.to_list hs)) in
            Format.asprintf "%a" (Expr.Fmt.pp_print_expr (cx, Ctx.dot)) e in
        let compare p what (e : expr) t =
            let v = eval i m.environments.(p) e w in
            let v' = Terms.value m.terms ~variables:m.variables ~rigids:[]
                ~bound:0 t w in
            if v <> v' then
                differ (Printf.sprintf "%s: %s, not %s" what (show_value v)
                    (show_value v')) (show p e) (Terms.show t) in
        let refused = ref 0 in
        Array.iteri (fun p (h : hyp) ->
            match h.core, view.contents.(p) with
            | (Flex _ | Defn _ | Fresh (_, _, _, Unbounded)), Nothing -> ()
            | Fact (e, vis, _), Assumption { usable ; formula }
                    when not (Expr.Provenance.is_derived h) ->
                if usable <> (vis = Visible) then
                    raise (Terms.Wrong "visibility");
                compare p "the assumption" e formula
            | Fresh (_, _, _, Bounded (d, vis)), Assumption { usable ; formula } ->
                if usable <> (vis = Visible) then
                    raise (Terms.Wrong "visibility");
                let Meaning f = snd m.terms.context.(p) in
                let expected =
                    member i (f [] w) (eval i m.environments.(p) d w) in
                if expected <> Terms.holds m.terms ~variables:m.variables
                        formula w then
                    differ "the domain" (show p d) (Terms.show formula)
            | (Fact _ | Fresh _), Unknown_assumption _
                    when not (Expr.Provenance.is_derived h) -> incr refused
            | Fact (_, Hidden, _), Omitted (_, None) -> ()
            | Fact (_, Visible, _), Omitted (_, Some _) -> ()
            | Fact (e, Visible, _), Proved (_, _, t) ->
                if Semantics.holds i m.environments.(p) e w
                    <> Terms.hypothesis_holds m.terms ~variables:m.variables t w
                then differ "the fact" (show p e) (match t with
                    | Assumed (_, t) -> Terms.show t
                    | Derived (ps, k, hs, c) ->
                        String.concat ", " (List.map Terms.show ps)
                        ^ " NEW " ^ string_of_int (Terms.int k) ^ " "
                        ^ String.concat ", " (List.map Terms.show hs)
                        ^ " PROVE " ^ Terms.show c)
            | _ -> raise (Terms.Wrong "wrong kind of content"))
            hs;
        compare (Array.length hs) "the goal" sq.active view.goal;
        (* no assumption is forgotten *)
        let C.Obligation (sent, _) = T.obligation view in
        let assumed = List.filter (function
            | C.Assumed _ -> true | C.Derived _ -> false) sent in
        if List.length assumed
            <> List.length (Expr.Provenance.assumptions sq.context) then
            raise (Terms.Wrong "number of assumptions");
        if !refused > 0 && List.exists (function
                | C.Derived (_, C.Suc _, _, _) -> true
                | _ -> false) sent then
            raise (Terms.Wrong "a fact about variables is sent, although an \
                assumption is unknown") in
    (show_sequent sq, fun () -> match test () with
        | () -> Same
        | exception Terms.Wrong msg -> Different msg
        | exception T.Refuse msg -> Refused msg)


let names =
    let same = lazy (Terms.same_names ()) in
    fun _ -> ("", fun () -> match Lazy.force same with
        | [] -> Same
        | (a, b) :: _ -> Different (a ^ " and " ^ b))


(****************************************************************************)
(* Soundness: witnesses                                                     *)
(****************************************************************************)

let accepted request ?(certificates = []) sq =
    let obligation = T.obligation (T.view sq) in
    List.exists (fun r -> C.check r obligation) certificates
    || (match Expr.Ee_search.find request obligation with
        | Some r -> C.check r obligation
        | None | exception Expr.Ee_search.Gave_up -> false)

let derived e = Expr.Provenance.mark_derived (noprops (Fact (e, Visible, NotSet)))

exception Not_accepted

(* The fact F(t) and the goal \EE x : F(x), or the fact \AA x : F(x) and the
goal F(t), for a random formula F and a random state function t. Here `\EE x`
quantifies over the behaviors with the same number of states and a value of `x`
in the universe. *)
let witness ~intro st =
    let open Generate in
    let scope = [Some { constant with arity = 1 ; max_argument = 1 } ;
        Some constant ; Some variable ; Some variable] in
    let hyps = [
        Flex (hint "y"); Flex (hint "z");
        Fresh (hint "c", Shape_expr, Constant, Unbounded);
        Fresh (hint "G", Shape_op 1, Constant, Unbounded) ] in
    let n = if Random.State.int st 4 = 0 then 2 else 1 in
    let inner = List.init n (fun _ -> Some variable) @ scope in
    let part () =
        let e = expr st inner ~level:(choose st [1; 3]) ~depth:3 in
        if bool st then e else begin
            (* a formula in which the bound variable is under ENABLED *)
            let x = ix (1 + Random.State.int st n) in
            let other () = expr st inner ~level:1 ~depth:1 in
            let e = app B.ENABLED [app (if bool st then B.Eq else B.Neq)
                [app B.Prime [x];
                 (if bool st then app B.Prime [other ()] else other ())]] in
            if bool st then e else app B.Neg [e]
        end in
    let body = app B.Conj [part (); part ()] in
    let ts = List.init n (fun _ ->
        if bool st then ix (choose st [3; 4])
        else expr st scope ~level:1 ~depth:1) in
    let substitution = List.fold_left (fun s t -> Expr.Subst.scons t s)
        (Expr.Subst.shift 0) ts in
    let instance = Expr.Subst.app_expr substitution body in
    let quantified = noprops (Tquant ((if intro then Exists else Forall),
        List.init n (fun k -> hint (Printf.sprintf "v%d" k)), body)) in
    let (fact, goal) =
        if intro then (instance, quantified) else (quantified, instance) in
    let sq = {
        context = Deque.of_list (List.map noprops hyps @ [derived fact]) ;
        active = Expr.Subst.app_expr (Expr.Subst.shift 1) goal } in
    let m = random_model st sq in
    let i = { m.terms.interpretation with variants = extensions } in
    let w = unroll m.point in
    let env = m.environments.(4) in
    (sq, fun () ->
        let request =
            if intro then Expr.Ee_search.EEIntro else Expr.Ee_search.AAElim in
        let some = tuples n [T.(C.TVar (nat 0)); C.TVar (T.nat 1); C.TBool true] in
        let certificates = List.map (fun es ->
            if intro then C.EEIntro es else C.AAElim es) some in
        if not (accepted request ~certificates sq) then raise Not_accepted;
        if List.exists (fun t -> List.exists (fun w ->
            not (List.mem (eval i env t w) universe)) (suffixes w)) ts then
            raise (Unsupported "the values of the witness");
        if holds i env fact w && not (holds i env goal w) then
            Different "accepted, and the goal is false"
        else Same)

let sound property st = match property st with
    | (sq, test) ->
        (show_sequent sq, fun () -> match test () with
            | result -> result
            | exception T.Refuse msg -> Refused msg
            | exception Not_accepted -> Refused "not accepted")


(****************************************************************************)
(* Soundness: facts about a new variable                                    *)
(****************************************************************************)

(* All obligations made of an assumption A, a formula F with a bound variable
x and a formula G from the lists below:

    A, \EE x : F  |-  G              by EEElim from  NEW VARIABLE x, F |- G
    A             |-  \AA x : F      by AAIntro from  NEW VARIABLE x |- F
    A             |-  \EE x : F      by EEIntro from  NEW VARIABLE x, [](x = t) |- F

if the fact is valid for all behaviors with at most two states (repeated or
not) that satisfy A. Then the obligation must be true for these behaviors, if it
is accepted; `\EE` quantifies over the behaviors with repeated states and
Boolean values of x. *)
module Facts = struct
    let ff = internal B.FALSE and tt = internal B.TRUE
    let neg e = app B.Neg [e]
    let conj es = noprops (List (And, es))
    let eq a b = app B.Eq [a; b]
    let neq a b = app B.Neq [a; b]
    let prime e = app B.Prime [e]
    let box e = app (B.Box true) [e]
    let square a v = noprops (Tsub (Box, a, v))
    let angle a v = noprops (Tsub (Dia, a, v))
    let pair a b = noprops (Tuple [a; b])

    (* formulas on y *)
    let states y = [
        tt; ff; y; neg y; box y; app B.Diamond [y]; square ff y; angle tt y;
        eq (prime y) y; neq (prime y) y; square (eq (prime y) ff) y;
        app B.ENABLED [neq (prime y) y]; box (eq (prime y) y);
        app B.Diamond [app B.UNCHANGED [y]];
        noprops (Fair (Weak, y, tt)); noprops (Fair (Strong, y, ff));
        ]

    let bodies x y = [
        x; neg x; box x; square (eq (prime x) (neg x)) x;
        conj [neg x; square (conj [eq (prime x) (neg x);
            app B.Disj [x; eq (prime y) y]]) (pair x y)];
        conj [x; square (conj [eq (prime x) (neg x);
            app B.Disj [x; eq (prime y) y]]) (pair x y)];
        box (eq x y); conj [eq x y; box (neq x y)];
        square (neq (prime x) x) y; square (eq (prime y) y) x;
        conj [box (neq x y); square (eq (prime x) x) (pair x y)];
        neq (prime x) x; box (eq (prime x) x);
        app B.Implies [box x; y]; app B.Implies [box (eq x y); box y];
        app B.ENABLED [neq (prime x) (prime y)];
        ]

    let witnesses y = [tt; y; neg y; prime y]

    (* How the assumption is written: hypotheses, and what is before `=>` in
    the goal. The index of y in the hypotheses is 1. *)
    type kind = Usable | Hidden_ | Antecedent | Domain_ | Unknown_ | Definition_
    let kinds = [Usable; Hidden_; Antecedent; Domain_; Unknown_; Definition_]

    let assumption kind (a : expr -> expr) =
        let fact vis e = noprops (Fact (e, vis, NotSet)) in
        match kind with
        | Usable -> [fact Visible (a (ix 1))]
        | Hidden_ -> [fact Hidden (a (ix 1))]
        | Antecedent -> []
        | Domain_ ->
            let set = noprops (If (a (ix 1), noprops (SetEnum [tt]),
                noprops (SetEnum []))) in
            [noprops (Fresh (hint "c", Shape_expr, Constant,
                Bounded (set, Hidden)))]
        | Unknown_ ->
            (* the rules do not know \cdot *)
            [fact Hidden (conj [a (ix 1); app B.Cdot [tt; tt]])]
        | Definition_ ->
            [noprops (Defn (noprops (Operator (hint "A", a (ix 1))), User,
                Hidden, Local));
             fact Hidden (ix 1)]

    let booleans = [Bool false; Bool true]

    let worlds =
        List.concat_map (fun n ->
            List.concat_map (fun values ->
                let states = Array.of_list (List.map (fun v -> [v]) values) in
                List.init n (fun loop -> unroll (world states loop 0)))
                (tuples n booleans)) [1; 2]

    let i = { interpretation with
        choose = (fun _ -> Bool false) ; hidden = true }

    (* The truth of the formulas: for each behavior, for each of its variants
    without and with x. *)
    let table = List.map (fun w ->
        (w, List.map (fun w -> (w, extensions ~values:booleans w)) (stuttering w)))
        worlds

    let on_y f w = Semantics.holds i [variable 0] f w
    let on_xy f w = Semantics.holds i [variable 1; variable 0] f w

    type truth = { plain : bool list ; repeated : bool list list ;
        extended : bool list list list }

    let truth_y f = {
        plain = List.map (fun (w, _) -> on_y f w) table ;
        repeated = List.map (fun (_, ws) ->
            List.map (fun (w, _) -> on_y f w) ws) table ;
        extended = [] }

    let truth_xy f = {
        plain = [] ; repeated = [] ;
        extended = List.map (fun (_, ws) ->
            List.map (fun (_, xs) -> List.map (on_xy f) xs) ws) table }

    (* [step a l r]: whether [r] is true wherever [a] and [l] are *)
    let for_all_repeated a p =
        List.for_all2 (fun a p -> List.for_all2 (fun a p ->
            not a || p) a p) a p

    let implied l r = List.map2 (List.map2 (List.for_all2 (fun l r ->
        not l || r))) l r

    let run ~report =
        let y = ix 1 in
        let count = ref 0 and wrong = ref 0 in
        let ays = List.mapi (fun k f -> (k, truth_y f)) (states y) in
        let bodies_ = List.mapi (fun k f -> (k, truth_xy f))
            (bodies (ix 1) (ix 2)) in
        let equations = List.mapi (fun k t -> (k, truth_xy (box (eq (ix 1) t))))
            (witnesses (ix 2)) in
        let constant b = List.map (fun (_, ws) ->
            List.map (fun (_, xs) -> List.map (fun _ -> b) xs) ws) table in
        let on_extended g = List.map2 (fun gs (_, ws) ->
            List.map2 (fun g (_, xs) -> List.map (fun _ -> g) xs) gs ws)
            g.repeated table in
        (* [valid]: the fact, for each repeated behavior; [goal]: the goal *)
        let test name request ka a ~hs ~concl ~premise ~goal ~valid ~truth =
            if for_all_repeated a.repeated valid then
                List.iter (fun kind ->
                    let hyps = noprops (Flex (hint "y"))
                        :: assumption kind (fun y -> List.nth (states y) ka) in
                    let n = List.length hyps in
                    (* in the fact, y is outside of x and the hypotheses *)
                    let hs = List.mapi (fun k h ->
                        noprops (Fact (h (ix (k + 1)) (ix (n + k + 1)),
                            Visible, NotSet))) hs in
                    let k = List.length hs in
                    let fact = derived (noprops (Sequent {
                        context = Deque.of_list
                            (noprops (Flex (hint "x")) :: hs) ;
                        active = concl (ix (k + 1)) (ix (n + k + 1)) })) in
                    let y = ix (n + 1) in
                    let g = match premise with
                        | None -> goal y
                        | Some p -> app B.Implies [p y; goal y] in
                    let g = if kind = Antecedent then
                            app B.Implies [List.nth (states y) ka; g]
                        else g in
                    let sq = { context = Deque.of_list (hyps @ [fact]) ;
                        active = g } in
                    match accepted request sq with
                    | false | exception T.Refuse _ -> ()
                    | true ->
                        incr count;
                        if not (List.for_all2 (fun a t -> not a || t)
                                a.plain truth) then begin
                            incr wrong;
                            if !wrong <= 3 then report name (show_sequent sq)
                        end) kinds in
        let formula l k x y = List.nth (l x y) k in
        List.iter (fun (ka, a) ->
            List.iter (fun (kf, f) ->
                let quantified q y =
                    noprops (Tquant (q, [hint "x"], formula bodies kf (ix 1)
                        (Expr.Subst.app_expr (Expr.Subst.shift 1) y))) in
                let some = List.map (List.exists (List.exists Fun.id)) f.extended in
                let all = List.map (List.for_all (List.for_all Fun.id)) f.extended in
                List.iter (fun (kg, g) ->
                    test "EEElim" Expr.Ee_search.EEElim ka a
                        ~hs:[formula bodies kf]
                        ~concl:(fun _ y -> List.nth (states y) kg)
                        ~premise:(Some (quantified Exists))
                        ~goal:(fun y -> List.nth (states y) kg)
                        ~valid:(implied f.extended (on_extended g))
                        ~truth:(List.map2 (fun s g -> not s || g) some g.plain))
                    ays;
                test "AAIntro" Expr.Ee_search.AAIntro ka a
                    ~hs:[] ~concl:(formula bodies kf) ~premise:None
                    ~goal:(quantified Forall)
                    ~valid:(implied (constant true) f.extended) ~truth:all;
                List.iter (fun (kt, t) ->
                    test "EEIntro" Expr.Ee_search.EEIntro ka a
                        ~hs:[fun x y -> box (eq x (List.nth (witnesses y) kt))]
                        ~concl:(formula bodies kf) ~premise:None
                        ~goal:(quantified Exists)
                        ~valid:(implied t.extended f.extended) ~truth:some)
                    equations) bodies_) ays;
        (!count, !wrong)
end


(****************************************************************************)

let properties = [
    ("soundness, witness of EEIntro", sound (witness ~intro:true));
    ("soundness, instance of AAElim", sound (witness ~intro:false));
    ("names of the operators", names);
    ("translation", same_value random_obligation);
    ("translation of temporal formulas", same_value temporal_obligation);
    ]

let run name property ~count ~seed =
    let same = ref 0 and refused = ref 0 and skipped = ref 0 and wrong = ref 0 in
    let reasons = Hashtbl.create 16 in
    let skip counter msg =
        incr counter;
        Hashtbl.replace reasons msg
            (1 + Option.value ~default:0 (Hashtbl.find_opt reasons msg)) in
    for k = 1 to count do
        let st = Random.State.make [| seed; k |] in
        let (shown, test) = property st in
        match test () with
        | Same -> incr same
        | Refused msg -> skip refused msg
        | Different msg ->
            incr wrong;
            if !wrong <= 3 then
                Printf.printf "\nWRONG %s, seed %d case %d\n%s\n---- %s\n%!"
                    name seed k shown msg
        | exception T.Too_large -> skip refused "too large"
        | exception Unsupported msg -> skip skipped ("not evaluated: " ^ msg)
    done;
    Printf.printf "%-34s ok %d, refused %d, skipped %d, WRONG %d\n%!"
        name !same !refused !skipped !wrong;
    if Sys.getenv_opt "VERBOSE" <> None then
        Hashtbl.iter (fun msg n -> Printf.printf "   %5d %s\n" n msg) reasons;
    !wrong = 0

let () =
    Generate.rich := true;
    let arg k default = if Array.length Sys.argv > k then Sys.argv.(k)
        else default in
    let count = int_of_string (arg 1 "5000") in
    let seed = int_of_string (arg 2 "1") in
    let only = String.split_on_char ';' (arg 3 "") in
    let results = List.map (fun (name, property) ->
        only <> [""] && not (List.mem name only)
        || run name property ~count ~seed) properties in
    let facts = "soundness, facts about a variable" in
    let results = (only <> [""] && not (List.mem facts only)
        || begin
            let (count, wrong) = Facts.run ~report:(fun rule shown ->
                Printf.printf "\nWRONG: accepted by %s, and false\n%s\n%!"
                    rule shown) in
            Printf.printf "%-34s accepted %d, WRONG %d\n%!" facts count wrong;
            wrong = 0 && count > 0
        end) :: results in
    if not (List.for_all Fun.id results) then exit 1
