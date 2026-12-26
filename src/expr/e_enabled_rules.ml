(* The rules about `ENABLED`. See the interface. *)
open Ext
open Property

module Subst = E_subst
module T = E_t
open E_t
module Visit = E_visit
module StringSet = Util.Coll.Ss

type set = (string, unit) Hashtbl.t


let collect_vars cx e primed =
    let found_hidden = ref false in
    let visitor =
        object (self: 'self)
        inherit [(set option) * (set option)]
            E_visit.iter_visible_hyp as super

        method expr (((a, b), cx) as scx) e =
            let inscope = ((a, b) <> (None, None)) in
            let recurse_ a b = function
                | None -> ()
                | Some arg ->
                    let scope = (a, b) in
                    self#expr (scope, cx) arg in
            let expand arg1 arg2 =
                recurse_ a None arg1;
                recurse_ None b arg2
                in
            match e.core with
            | Apply ({core=Internal Prime}, [arg]) ->
                let scope = (b, None) in
                self#expr (scope, cx) arg
            | Ix n ->
                begin
                assert (n >= 1);
                let hyp = E_t.get_val_from_id cx n in
                let prime_scope = match a with
                    | None -> false
                    | _ -> true in
                match hyp.core with
                    | Flex name ->
                        let var_name = name.core in
                        begin
                        match a with
                        | None -> ()
                        | Some primed_vars ->
                            Hashtbl.replace primed_vars var_name ()
                        end
                    | Fresh (_, _, kind, _) ->
                        begin
                        match kind with
                        | Constant -> ()
                        | State -> if prime_scope then
                            found_hidden := true
                        | Action
                        | Temporal
                        | Unknown -> if inscope then
                            found_hidden := true
                        end
                    | Defn (_, _, Hidden, _) ->
                        let e_level = E_levels.get_level e in
                        if (
                                (prime_scope && (e_level >= 1)) ||
                                ((not prime_scope) && (e_level >= 2))) then
                            found_hidden := true
                    | _ -> ()
                end
            | Apply ({core=Internal ENABLED}, [arg1]) ->
                expand (Some arg1) None
            | Apply ({core=Internal Cdot}, [arg1; arg2]) ->
                expand (Some arg1) (Some arg2)
            | Apply ({core=Internal UNCHANGED}, _)
            | Sub _
                    when inscope ->
                let e_ = E_action.expand_propositional_action_operators e in
                self#expr scx e_
            | _ -> super#expr scx e
    end
    in
    let primed_vars = Hashtbl.create 16 in
    let scx = if primed then
            ((None, Some primed_vars), cx)
        else
            ((Some primed_vars, None), cx) in
    visitor#expr scx e;
    if !found_hidden then
        None
    else
        Some (E_visit.set_to_list primed_vars)


let collect_primed_vars cx e =
    collect_vars cx e true


let axioms cx expr =
    let expr = E_levels.compute_level cx expr in

    (* TODO: consider including equality (constructor `Eq`)
    in addition to equivalence
    *)
    let check_active cx_goal expr =
        begin
        let core = match expr.core with

        (* ------------------------------------------------
        ENABLED commutes with existential quantification

            ENABLED (\E i \in S:  A(i)) <=> \E i \in S:  ENABLED A(i)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED}, [
                {core=Quant (
                    Exists,
                    [(nm_a, Constant, Domain dom_a)],
                    {core=Apply (a, [{core=Ix 1}])})}
                ])};
            {core=Quant (
                    Exists,
                    [(nm_b, Constant, Domain dom_b)],
                    {core=Apply ({core=Internal ENABLED},
                        [{core=Apply (b, [{core=Ix 1}])}])})}
            ])
        (* (\E i \in S:  ENABLED A(i)) <=> ENABLED (\E i \in S:  A(i)) *)
        | Apply ({core=Internal Equiv}, [
            {core=Quant (
                    Exists,
                    [(nm_b, Constant, Domain dom_b)],
                    {core=Apply ({core=Internal ENABLED},
                        [{core=Apply (b, [{core=Ix 1}])}])})};
            {core=Apply ({core=Internal ENABLED}, [
                {core=Quant (
                    Exists,
                    [(nm_a, Constant, Domain dom_a)],
                    {core=Apply (a, [{core=Ix 1}])})}
                ])}
            ]) when (
                (E_eq.expr dom_a dom_b) &&
                (E_eq.expr a b) &&
                ((E_levels.get_level dom_a) <= 1)
                )
            ->
                Internal TRUE

        (* ------------------------------------------------
        ENABLED distributes over disjunction

            ENABLED (a \/ b) <=> (ENABLED a \/ ENABLED b)
            ENABLED (a \/ b) <=> (ENABLED b \/ ENABLED a)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Disj}, [a; b])}]
                )};
            {core=Apply ({core=Internal Disj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])}
            ])
        (* (ENABLED a \/ ENABLED b) <=> ENABLED (a \/ b)
           (ENABLED b \/ ENABLED a) <=> ENABLED (a \/ b)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal Disj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])};
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Disj}, [a; b])}]
                )}
            ]) when (
                ((E_eq.expr a c) && (E_eq.expr b d)) ||
                ((E_eq.expr a d) && (E_eq.expr b c)) )
            ->
                let a_level = E_levels.get_level a in
                let b_level = E_levels.get_level b in
                assert (a_level <= 2);
                assert (b_level <= 2);
                Internal TRUE

        (* ------------------------------------------------
        ENABLED distributes over conjunction of actions
        with disjoint sets of primed variables

           ENABLED (a /\ b) <=> (ENABLED a /\ ENABLED b)
           ENABLED (a /\ b) <=> (ENABLED b /\ ENABLED a)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [a; b])}]
                )};
            {core=Apply ({core=Internal Conj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])}
            ])
        (* (ENABLED a /\ ENABLED b) <=> ENABLED (a /\ b)
           (ENABLED b /\ ENABLED a) <=> ENABLED (a /\ b)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal Conj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])};
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [a; b])}]
                )}
            ]) when (
                ((E_eq.expr a c) && (E_eq.expr b d)) ||
                ((E_eq.expr a d) && (E_eq.expr b c)) )
            ->
                let a_variables = collect_primed_vars cx_goal a in
                let b_variables = collect_primed_vars cx_goal b in
                begin
                match (a_variables, b_variables) with
                | (Some a_variables, Some b_variables) ->
                    let cap = List.filter
                        (fun x -> List.mem x a_variables) b_variables in
                    let isempty = (List.length cap) = 0 in
                    (* assert actions *)
                    let a_level = E_levels.get_level a in
                    let b_level = E_levels.get_level b in
                    assert (a_level <= 2);
                    assert (b_level <= 2);
                    if isempty then
                        Internal TRUE
                    else
                        expr.core
                | _ -> expr.core
                end

        (* ------------------------------------------------
        State predicates can be pulled outside ENABLED

           ENABLED (a /\ b) <=> (a /\ ENABLED b)
           ENABLED (b /\ a) <=> (a /\ ENABLED b)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [c; d])}]
                )};
            {core=Apply ({core=Internal Conj}, [
                    a;
                    {core=Apply ({core=Internal ENABLED}, [b])}
                ])}
            ])
        (* (a /\ ENABLED b) <=> ENABLED (a /\ b)
           (a /\ ENABLED b) <=> ENABLED (b /\ a)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal Conj}, [
                    a;
                    {core=Apply ({core=Internal ENABLED}, [b])}
                ])};
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [c; d])}]
                )}
            ]) when (
                ((E_eq.expr a c) && (E_eq.expr b d)) ||
                ((E_eq.expr a d) && (E_eq.expr b c)) )
            ->
                let a_level = E_levels.get_level a in
                let b_level = E_levels.get_level b in
                if (a_level <= 1) && (b_level <= 2) then
                    Internal TRUE
                else
                    expr.core
        | _ -> expr.core
        in
        core @@ expr
        end in
    let sq = match expr.core with
        | Sequent sq -> sq
        | _ -> assert false in
    let (_, cx_goal) =
        let visitor = object (self: 'self)
            inherit [unit] E_visit.iter_visible_hyp
        end in
        visitor#hyps ((), cx) sq.context in
    let new_active = check_active cx_goal sq.active in
    let sq = {sq with active=new_active} in
    noprops (Sequent sq)



let collect_top_conjuncts cx e =
    (* Return list of conjuncts. *)
    let conjuncts = ref Deque.empty in
    let visitor =
        object (self: 'self)
        inherit [unit] E_visit.iter

        method expr (((_), cx) as scx) e =
            match e.core with
            | Apply ({core=Internal Conj}, [a; b]) ->
                self#expr scx a;
                self#expr scx b
            | List (And, es) ->
                List.iter (self#expr scx) es
            | _ ->
                conjuncts := Deque.snoc !conjuncts e
    end
    in
    let scx = ((), cx) in
    visitor#expr scx e;
    Deque.to_list !conjuncts


let group_conjuncts cx conjuncts =
    (* compute the primed variables of each conjunct *)
    let primed_variables = List.map (collect_primed_vars cx) conjuncts in
    (* return single group if any set of primed variables is `None` *)
    let has_none = List.exists
        (fun x -> match x with
            | None -> true
            | _ -> false) primed_variables in
    if has_none then
        [conjuncts]
    else
    begin
    (* split into minimal classes with disjoint sets of primed variables *)
    let primed_variables = List.map
        (fun x -> match x with
            | None -> assert false
            | Some x -> StringSet.of_seq (Stdlib.List.to_seq x)) primed_variables in
    let vars_conjuncts = List.map2 (fun a b -> (a, [b]))
        primed_variables conjuncts in
        (* (StringSet, expr list) list *)
    let groups: (StringSet.t * (E_t.expr list)) list ref = ref [] in
    let f (vars, es) =
        let (other, intersecting) = List.partition
            (fun (a, b) -> StringSet.disjoint a vars) !groups in
        let f (vars_a, es_a) (vars_b, es_b) =
            (StringSet.union vars_a vars_b, List.append es_a es_b) in
        let merged = List.fold_left f (vars, es) intersecting in
        groups := merged :: other in
    List.iter f vars_conjuncts;
    match !groups with
    | [_] -> [conjuncts]
        (* in the given order: `rewrites` stops when the expression
        does not change any more *)
    | groups -> List.map snd groups
    end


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
class enabled_rewriter =
  object (self : 'self)
  inherit [unit] E_visit.map_visible_hyp as super

  method expr scx oe =
    if has oe not_rewritten then oe else
    let cx = snd scx in
    begin
    let core = match oe.core with

    (* ------------------------------------------------
    ENABLED commutes with existential quantification

        ENABLED (\E i \in S:  A(i)) --> \E i \in S:  ENABLED A(i)
    *)
    | Apply ({core=Internal ENABLED}, [
            {core=Quant (
                Exists,
                [(nm, Constant, Domain dom)],
                e)}]) when (E_rigid.is_state_level cx dom) ->
        (* recurse *)
        let dom = self#expr scx dom in
        let e =
            let h =
                let bound = Bounded (dom, Visible) in
                let h_ = Fresh (nm, Shape_expr, Constant, bound) in
                h_ @@ nm in
            let scx =
                let (s, cx) = scx in
                let cx = Deque.snoc cx h in
                (s, cx) in
            self#expr scx e in
        (* form result *)
        let enabled_a_core = Apply (noprops (Internal ENABLED), [e]) in
        let enabled_a = noprops enabled_a_core in
        let core = Quant (
            Exists,
            [(nm, Constant, Domain dom)],
            enabled_a) in
        core

    (* ------------------------------------------------
    ENABLED distributes over disjunction

        ENABLED (a \/ b) --> (ENABLED a) \/ (ENABLED B)
    *)
    | Apply ({core=Internal ENABLED},
            [{core=Apply ({core=Internal Disj}, [a; b])}]) ->
        let a_level = E_levels.get_level a in
        let b_level = E_levels.get_level b in
        assert (a_level <= 2);
        assert (b_level <= 2);
        (* recurse *)
        let a = self#expr scx a in
        let b = self#expr scx b in
        (* form result *)
        let enabled_a_core = Apply (noprops (Internal ENABLED), [a]) in
        let enabled_b_core = Apply (noprops (Internal ENABLED), [b]) in
        let enabled_a = noprops enabled_a_core in
        let enabled_b = noprops enabled_b_core in
        let core = Apply (noprops (Internal Disj), [enabled_a; enabled_b]) in
        core

    (* ------------------------------------------------

        ENABLED \/ a
                ...
                \/ b
        -->
        \/ ENABLED a
        ...
        \/ ENABLED b
    *)
    | Apply ({core=Internal ENABLED},
            [{core=List (Or, es)}]) ->
        (* recurse *)
        let es = List.map (self#expr scx) es in
        (* form result *)
        let enabled_disjuncts = List.map
            (fun e ->
                let enabled = Apply (noprops (Internal ENABLED), [e]) in
                let enabled = noprops enabled in
                enabled)
            es in
        let core = List (Or, enabled_disjuncts) in
        core

    (* ------------------------------------------------
    ENABLED distributes within the ternary conditional

        ENABLED (IF p THEN a ELSE b) --> IF p THEN ENABLED a ELSE ENABLED B
    *)
    | Apply ({core=Internal ENABLED},
            [{core=If (p, a, b)}]) when (E_rigid.is_state_level cx p) ->
        (* recurse *)
        let p = self#expr scx p in
        let a = self#expr scx a in
        let b = self#expr scx b in
        (* form result *)
        let enabled_a_core = Apply (noprops (Internal ENABLED), [a]) in
        let enabled_b_core = Apply (noprops (Internal ENABLED), [b]) in
        let enabled_a = noprops enabled_a_core in
        let enabled_b = noprops enabled_b_core in
        let core = If (p, enabled_a, enabled_b) in
        core

    (* ------------------------------------------------
    ENABLED distributes within the CASE conditional

        ENABLED (CASE
            p1 -> a1
            [] ...
            [] pk -> ak
            [ [] OTHER -> b ])

    equals

        CASE
            p1 -> ENABLED a1
            [] ...
            [] pk -> ENABLED ak
            [ [] OTHER -> ENABLED b ]

    if the guards are state predicates, at most one of them is true, and one
    is true if there is no OTHER. If several guards are true, the value of
    CASE is that of any arm whose guard is true, the same choice for the
    same set of values. So a next state that makes one arm true need not
    make the CASE true, and CASE p -> TRUE [] p -> FALSE is not known.
    If no guard is true, the value of CASE need not be Boolean.
    The condition is part of the result:

        IF condition THEN CASE ... ELSE ENABLED (CASE ...)
    *)
    | Apply ({core=Internal ENABLED},
            [{core=Case (arms, other)}])
            when List.for_all (fun (p, _) -> E_rigid.is_state_level cx p) arms ->
        (* recurse *)
        let arms = List.map
            (fun (p, a) -> (self#expr scx p, self#expr scx a)) arms in
        let other = Option.map (self#expr scx) other in
        (* form result *)
        let enabled a =
            noprops (Apply (noprops (Internal ENABLED), [a])) in
        let rewritten = Case (
            List.map (fun (p, a) -> (p, enabled a)) arms,
            Option.map enabled other) in
        let guards = List.map fst arms in
        let rec exclusive = function
            | [] -> []
            | p :: ps ->
                List.map (fun q ->
                    noprops (Apply (noprops (Internal Neg),
                        [noprops (List (And, [p; q]))]))) ps
                @ exclusive ps in
        let total = match other with
            | Some _ -> []
            | None -> [noprops (List (Or, guards))] in
        begin match exclusive guards @ total with
        | [] -> rewritten
        | conditions ->
            let rest = enabled (noprops (Case (arms, other))) in
            If (noprops (List (And, conditions)),
                noprops rewritten,
                assign rest not_rewritten ())
        end

    (* ------------------------------------------------
    ENABLED distributes over conjunction of actions
    with disjoint sets of primed variables

        ENABLED (a /\ ... /\ b) --> ENABLED a /\ ... /\ ENABLED b
            where a, ..., b have disjoint sets of primed variables
    *)
    | Apply ({core=Internal ENABLED},
        [({core=Apply ({core=Internal Conj}, es)} as expr)])
    | Apply ({core=Internal ENABLED},
        [({core=List (And, es)} as expr)]) ->
        let conjuncts = collect_top_conjuncts cx expr in
        (* recurse *)
        let conjuncts = List.map (self#expr scx) conjuncts in
        (* form result *)
        let groups: E_t.expr list list = group_conjuncts cx conjuncts in
        let enabled_conjuncts = List.map
            (fun es ->
                let conj = (if ((List.length es) > 1) then
                        List (And, es)
                    else
                        (List.hd es).core)
                    in
                let conj = noprops conj in
                let enabled = Apply (noprops (Internal ENABLED), [conj]) in
                let enabled = noprops enabled in
                enabled) groups in
        let core = (if ((List.length enabled_conjuncts) > 1) then
                List (And, enabled_conjuncts)
            else
                (List.hd enabled_conjuncts).core)
            in
        core

    (* ------------------------------------------------
    State predicates can be pulled outside ENABLED

       ENABLED a --> a
       ENABLED a --> a /\ TRUE    if `a` may have a value that is not Boolean
    *)
    | Apply ({core=Internal ENABLED}, [a])
            when (E_rigid.is_state_level cx a) ->
        let a = self#expr scx a in
        if is_boolean a then a.core
        else List (And, [a; noprops (Internal TRUE)])

    (* ------------------------------------------------
    Assignments are satisfiable

       ENABLED (x' = t) --> TRUE
        when t is a constant or state function
    *)
    | Apply ({core=Internal ENABLED} as enabled_op,
        [{core=Apply ({core=Internal Eq} as eq_op,
            [{core=Apply ({core=Internal Prime},
                [{core=Ix n}])} as xp; t])}])
            when (E_rigid.is_state_level cx t) ->
        let hyp = T.get_val_from_id cx n in
        begin match hyp.core with
        | Flex _ -> Internal TRUE
        | _ ->
            let t = self#expr scx t in
            let eq = Apply (eq_op, [xp; t]) in
            Apply (enabled_op, [noprops eq])
        end

    (* ------------------------------------------------
    Satisfiability of set containment

        ENABLED (x' \in S) --> S # {}
    *)
    | Apply ({core=Internal ENABLED} as enabled_op,
        [{core=Apply ({core=Internal Mem} as mem_op,
            [{core=Apply ({core=Internal Prime},
                [{core=Ix n}])} as xp; t])}])
            when (E_rigid.is_state_level cx t) ->
        let hyp = T.get_val_from_id cx n in
        begin match hyp.core with
        | Flex _ -> Apply (noprops (Internal Neq), [
                t;
                noprops (SetEnum [])
            ])
        | _ ->
            let t = self#expr scx t in
            let mem = Apply (mem_op, [xp; t]) in
            Apply (enabled_op, [noprops mem])
        end

    | _ -> (super#expr scx oe).core
    in
    let expr = noprops core in
    let expr = E_levels.compute_level cx expr in
    expr
    end

end


let rewrites cx expr =
    let expr = E_levels.compute_level cx expr in
    let visitor = new enabled_rewriter in
    let scx = ((), cx) in
    let old_expr = ref expr in
    let new_expr = ref (visitor#expr scx !old_expr) in
    while (not (E_eq.expr !new_expr !old_expr)) do
        (*
        print_string (E_fmt.string_of_expr cx !old_expr);
        print_string (E_fmt.string_of_expr cx !new_expr);
        *)
        old_expr := !new_expr;
        new_expr := visitor#expr scx !old_expr
    done;
    !new_expr


(* The condition for `ENABLEDrules`
==========================================================================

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


let rules cx expr =
    let expr = E_levels.compute_level cx expr in
    (* TODO: consider including equality (constructor `Eq`)
    in addition to equivalence
    *)
    let check_active cx_goal expr =
        begin
        let core = match expr.core with
        (* Proof rule
            A <=> B  |-  ENABLED A <=> ENABLED B
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ])
            ->
                Apply (noprops (Internal Equiv), [a; b])

        (* Proof rule
            A => B  |-  ENABLED A => ENABLED B
        *)
        | Apply ({core=Internal Implies}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ])
            ->
                Apply (noprops (Internal Implies), [a; b])

        | _ -> expr.core
        in
        core @@ expr
        end in
    let sq = match expr.core with
        | Sequent sq -> sq
        | _ -> assert false in
    let (_, cx_goal) =
        let visitor = object (self: 'self)
            inherit [unit] E_visit.iter_visible_hyp
        end in
        visitor#hyps ((), cx) sq.context in
    let new_active = check_active cx_goal sq.active in
    let sq = {sq with active=new_active} in
    noprops (Sequent sq)
