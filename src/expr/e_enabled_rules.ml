(* The rules about `ENABLED`. See the interface. *)
open Ext
open Property

open E_t

module StringSet = Util.Coll.Ss


let enabled (a: expr): expr =
    noprops (Apply (noprops (Internal ENABLED), [a]))

let apply_builtin b args: expr =
    noprops (Apply (noprops (Internal b), args))

let conj = function
    | [a] -> a
    | es -> noprops (List (And, es))


(* The names of the variables that occur in the action `e` under a prime (that
is, that `ENABLED e` binds), or nothing if they are not known, because `e`
contains a hidden definition or a declared operator of a level that allows it
to depend on the next state. Two variables with the same name are taken for
the same variable. *)
let primed_variables (cx: ctx) (e: expr): StringSet.t option =
    let module M = struct exception Not_known end in
    let variables = ref StringSet.empty in
    (* The state tells what `ENABLED e` binds here: what is not under a prime,
    and what is. *)
    let visitor = object (self: 'self)
        inherit [bool * bool] E_visit.iter_visible_hyp as super

        method expr (((unprimed, primed), cx) as scx) e =
            match e.core with
            | Apply ({core=Internal (Prime | StrongPrime)}, [a]) ->
                self#expr ((primed, false), cx) a
            | Ix n ->
                (* the least level of what can depend on a bound state *)
                let bound =
                    if unprimed then 1 else if primed then 2 else 4 in
                let hidden level = if level >= bound then raise M.Not_known in
                begin match (get_val_from_id cx n).core with
                | Flex name ->
                    if unprimed then
                        variables := StringSet.add name.core !variables
                | Fresh (_, _, Constant, _) -> ()
                | Fresh (_, _, State, _) -> hidden 1
                | Fresh (_, _, (Action | Temporal | Unknown), _) -> hidden 3
                | Defn _ -> hidden (E_levels.level_of cx e)
                | FreshTuply _ | Fact _ -> raise M.Not_known
                end
            | Apply ({core=Internal ENABLED}, [a]) ->
                self#expr ((unprimed, false), cx) a
            | Apply ({core=Internal Cdot}, [a; b]) ->
                self#expr ((unprimed, false), cx) a;
                self#expr ((false, primed), cx) b
            | Apply ({core=Internal UNCHANGED}, _)
            | Sub _ ->
                self#expr scx (E_action.expand_propositional_action_operators e)
            | _ -> super#expr scx e
    end in
    match visitor#expr ((false, true), cx) e with
    | () -> Some !variables
    | exception M.Not_known -> None


(* Apply `f` to the goal of a sequent, in the context of the goal. *)
let map_goal (cx: ctx) (e: expr) (f: ctx -> expr -> expr): expr =
    match (E_levels.compute_level cx e).core with
    | Sequent sq ->
        let cx = Deque.append cx sq.context in
        noprops (Sequent {sq with active = f cx sq.active})
    | _ -> invalid_arg "Expr.Enabled_rules: not a sequent"


(****************************************************************************)
(* Axioms                                                                   *)
(****************************************************************************)

(* Whether `e <=> f` is an axiom. *)
let is_axiom (cx: ctx) (e: expr) (f: expr): bool =
    let equal = E_eq.expr in
    let same_pair (a, b) (c, d) =
        (equal a c && equal b d) || (equal a d && equal b c) in
    match e.core, f.core with
    (* ENABLED (\E i \in S:  A)  <=>  \E i \in S:  ENABLED A
       if S is a state function *)
    | Apply ({core=Internal ENABLED},
            [{core=Quant (Exists, [(_, Constant, Domain dom_a)], a)}]),
      Quant (Exists, [(_, Constant, Domain dom_b)],
            {core=Apply ({core=Internal ENABLED}, [b])}) ->
        equal dom_a dom_b && equal a b && E_rigid.is_state_level cx dom_a

    (* ENABLED (A \/ B)  <=>  (ENABLED A \/ ENABLED B) *)
    | Apply ({core=Internal ENABLED},
            [{core=Apply ({core=Internal Disj}, [a; b])}]),
      Apply ({core=Internal Disj}, [
            {core=Apply ({core=Internal ENABLED}, [c])};
            {core=Apply ({core=Internal ENABLED}, [d])}]) ->
        same_pair (a, b) (c, d)

    (* ENABLED (A /\ B)  <=>  (ENABLED A /\ ENABLED B)
       if no variable is primed in A and in B *)
    | Apply ({core=Internal ENABLED},
            [{core=Apply ({core=Internal Conj}, [a; b])}]),
      Apply ({core=Internal Conj}, [
            {core=Apply ({core=Internal ENABLED}, [c])};
            {core=Apply ({core=Internal ENABLED}, [d])}])
            when same_pair (a, b) (c, d) ->
        begin match primed_variables cx a, primed_variables cx b with
        | Some vars_a, Some vars_b -> StringSet.disjoint vars_a vars_b
        | _ -> false
        end

    (* ENABLED (P /\ A)  <=>  (P /\ ENABLED A)
       if P is a state predicate *)
    | Apply ({core=Internal ENABLED},
            [{core=Apply ({core=Internal Conj}, [a; b])}]),
      Apply ({core=Internal Conj}, [
            p; {core=Apply ({core=Internal ENABLED}, [c])}]) ->
        same_pair (a, b) (p, c) && E_rigid.is_state_level cx p

    | _ -> false


let axioms cx e =
    map_goal cx e (fun cx goal ->
        match goal.core with
        | Apply ({core=Internal Equiv}, [a; b])
                when is_axiom cx a b || is_axiom cx b a ->
            Internal TRUE @@ goal
        | _ -> goal)


(****************************************************************************)
(* Rewriting                                                                *)
(****************************************************************************)

let rec conjuncts (e: expr): expr list =
    match e.core with
    | Apply ({core=Internal Conj}, es)
    | List (And, es) -> List.concat (List.map conjuncts es)
    | _ -> [e]


(* The minimal groups of conjuncts such that no variable is primed in two
groups. A single group if the primed variables are not known. *)
let independent_groups (cx: ctx) (es: expr list): expr list list =
    let add groups e =
        match groups, primed_variables cx e with
        | None, _ | _, None -> None
        | Some groups, Some vars ->
            let (other, intersecting) = List.partition
                (fun (vars', _) -> StringSet.disjoint vars vars') groups in
            let merge (vars_a, es_a) (vars_b, es_b) =
                (StringSet.union vars_a vars_b, es_a @ es_b) in
            Some (List.fold_left merge (vars, [e]) intersecting :: other) in
    match List.fold_left add (Some []) es with
    | None | Some [_] ->
        (* In the given order: `rewrites` stops when the expression does not
        change any more. *)
        [es]
    | Some groups -> List.map snd groups


let rec is_boolean (e: expr): bool =
    (* Whether the value of `e` is `TRUE` or `FALSE` whatever the values of
    its identifiers are, by the form of `e`. *)
    match e.core with
    | Internal (TRUE | FALSE)
    | Apply ({core=Internal (
            Conj | Disj | Implies | Equiv | Neg
            | Eq | Neq | Mem | Notmem | Subseteq
            | ENABLED | UNCHANGED)}, _)
    | List ((And | Or), _ :: _ :: _)
    | Quant _
    | Sub _ -> true
    | Parens (e, _) -> is_boolean e
    | _ -> false


(* The result of the rewriting of `ENABLED CASE` for the case that the
rewriting does not cover: not to be rewritten again. *)
let not_rewritten: unit pfuncs =
    Property.make "Expr.Enabled_rules.not_rewritten"


(* Rewrites `ENABLED A` to an expression with the same VALUE, not only the
same truth: `ENABLED A` is `TRUE` or `FALSE` also if `A` is not Boolean, for
example a constant about which nothing is known. *)
class rewriter = object (self: 'self)
    inherit [unit] E_visit.map_visible_hyp as super

    method expr ((_, cx) as scx) e =
        if has e not_rewritten then
            e
        else begin
            let e = match e.core with
                | Apply ({core=Internal ENABLED}, [a]) ->
                    begin match self#enabled scx a with
                    | Some e -> e
                    | None -> super#expr scx e
                    end
                | _ -> super#expr scx e in
            E_levels.compute_level cx (noprops e.core)
        end

    (* The rewriting of `ENABLED a`, if a rule applies. The parts of `a` are
    rewritten too. *)
    method private enabled ((_, cx) as scx) (a: expr): expr option =
        let state_level = E_rigid.is_state_level cx in
        let expr = self#expr scx in
        match a.core with
        (* ENABLED (\E i \in S:  A)  -->  \E i \in S:  ENABLED A
           if S is a state function *)
        | Quant (Exists, ([(_, Constant, Domain dom)] as bounds), a)
                when state_level dom ->
            let (scx, bounds) = self#bounds scx bounds in
            Some (noprops (
                Quant (Exists, bounds, enabled (self#expr scx a))))

        (* ENABLED (A \/ B)  -->  ENABLED A \/ ENABLED B *)
        | Apply ({core=Internal Disj}, es) ->
            Some (apply_builtin Disj (List.map (fun e -> enabled (expr e)) es))
        | List (Or, es) ->
            Some (noprops (
                List (Or, List.map (fun e -> enabled (expr e)) es)))

        (* ENABLED (IF p THEN A ELSE B)  -->
                IF p THEN ENABLED A ELSE ENABLED B
           if p is a state predicate *)
        | If (p, a, b) when state_level p ->
            let p = expr p in
            let a = expr a in
            Some (noprops (If (p, enabled a, enabled (expr b))))

        | Case (arms, other)
                when List.for_all (fun (p, _) -> state_level p) arms ->
            let arms = List.map (fun (p, a) -> (expr p, expr a)) arms in
            Some (self#enabled_case arms (Option.map expr other))

        (* ENABLED (A /\ ... /\ B)  -->  ENABLED A /\ ... /\ ENABLED B
           if no variable is primed in two of the conjuncts *)
        | Apply ({core=Internal Conj}, _)
        | List (And, _) ->
            let groups =
                independent_groups cx (List.map expr (conjuncts a)) in
            Some (conj (List.map (fun es -> enabled (conj es)) groups))

        (* ENABLED p  -->  p
           ENABLED p  -->  p /\ TRUE   if p may have a value that is not
                                       Boolean
           if p is a state predicate *)
        | _ when state_level a ->
            let a = expr a in
            Some (if is_boolean a then a
                else conj [a; noprops (Internal TRUE)])

        (* ENABLED (x' = t)  -->  TRUE
           ENABLED (x' \in S)  -->  S # {}
           if x is a variable, and t and S are state functions *)
        | Apply ({core=Internal ((Eq | Mem) as op)}, [
                {core=Apply ({core=Internal Prime}, [{core=Ix n}])}; t])
                when state_level t ->
            begin match (get_val_from_id cx n).core with
            | Flex _ ->
                Some (match op with
                    | Eq -> noprops (Internal TRUE)
                    | _ -> apply_builtin Neq [t; noprops (SetEnum [])])
            | _ -> None
            end

        | _ -> None

    (* ENABLED (CASE p1 -> A1 [] ... [] pk -> Ak [ [] OTHER -> B ])

    equals

        CASE p1 -> ENABLED A1 [] ... [] pk -> ENABLED Ak
            [ [] OTHER -> ENABLED B ]

    if the guards are state predicates, at most one of them is true, and one
    is true if there is no OTHER. If several guards are true, the value of
    CASE is that of any arm whose guard is true, the same choice for the
    same set of values. So a next state that makes one arm true need not
    make the CASE true, and CASE p -> TRUE [] p -> FALSE is not known.
    If no guard is true, the value of CASE need not be Boolean.

    The condition is part of the result:

        IF condition THEN CASE ... ELSE ENABLED (CASE ...)
    *)
    method private enabled_case arms other =
        let rewritten = noprops (Case (
            List.map (fun (p, a) -> (p, enabled a)) arms,
            Option.map enabled other)) in
        let guards = List.map fst arms in
        let rec exclusive = function
            | [] -> []
            | p :: ps ->
                List.map (fun q ->
                    apply_builtin Neg [conj [p; q]]) ps @ exclusive ps in
        let total = match other with
            | Some _ -> []
            | None -> [noprops (List (Or, guards))] in
        match exclusive guards @ total with
        | [] -> rewritten
        | conditions ->
            let rest = enabled (noprops (Case (arms, other))) in
            noprops (If (
                conj conditions,
                rewritten,
                assign rest not_rewritten ()))
end


let rewrites cx e =
    let visitor = new rewriter in
    let rec fixpoint e =
        let e' = visitor#expr ((), cx) e in
        if E_eq.expr e e' then e' else fixpoint e' in
    fixpoint (E_levels.compute_level cx e)


(****************************************************************************)
(* Rules                                                                    *)
(****************************************************************************)

(* The condition for `ENABLEDrules`

The rules

    A => B  |-  ENABLED A => ENABLED B
    A <=> B  |-  ENABLED A <=> ENABLED B

are correct only if the premise holds of the current state and EVERY next
state: `ENABLED` quantifies over the next state. The premise is what the
rest of the proof shows from the context of the obligation, for the current
behavior. So the context must not say anything about the next state, which
is the case if every assumption of the context has at most level 1:

  Let the assumptions hold of a behavior `s`, let `t` be a state, and let
  `s'` be a behavior that starts with the first state of `s`, followed by
  `t`. An assumption of level at most 1 depends only on the first state of
  the behavior, so all assumptions hold of `s'`. By the invariant of
  `Expr.Provenance.derived`, all proved facts of the context hold of `s'`
  too. The context implies the premise, hence the premise holds of `s'`,
  that is of the first state of `s` and the next state `t`.

The argument is about all assumptions, whether the step uses them or not:
the proof of a usable fact can depend on a hidden assumption. It does not
depend on the structure of the proof or on the name of the pragma.

The declared operators have the same value in `s` and in `s'`. This is
no restriction: the obligation is valid if it holds for all their values,
and an assumption about the current value of a `NEW ACTION a` has level 2.
*)
let holds_for_every_next_state (sq: sequent): bool =
    match
        let e = noprops (Sequent sq) in
        let e = E_levels.recompute_level Deque.empty e in
        begin match e.core with
        | Sequent sq ->
            List.for_all
                (fun (a: E_provenance.assumption) ->
                    E_levels.level_of a.cx a.formula <= 1)
                (E_provenance.assumptions sq.context)
        | _ -> false
        end
    with
    | verdict -> verdict
    | exception Failure _ -> false


(* The verdict of `holds_for_every_next_state` for the obligation that
carries this property. It is computed for the obligation as it has been
generated, before the preparation for the provers, which does not maintain
the provenance of the facts. The absence of the property means refusal. *)
let allowed: bool pfuncs =
    Property.make "Expr.Enabled_rules.allowed"


let rules cx e =
    map_goal cx e (fun _ goal ->
        match goal.core with
        | Apply ({core=Internal (Equiv | Implies)} as op, [
                {core=Apply ({core=Internal ENABLED}, [a])};
                {core=Apply ({core=Internal ENABLED}, [b])}]) ->
            noprops (Apply (op, [a; b]))
        | _ -> goal)
