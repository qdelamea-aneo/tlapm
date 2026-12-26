(* Expansion of the definitions that the operators `ENABLED` and `\cdot` have to
see. See the interface. *)
open Ext
open Property

module Subst = E_subst
module T = E_t
open E_t
module Visit = E_visit


let assert_level_bounds (level: int) =
    assert ((level = 1) || (level = 2))
let init_level level init_value =
    (* initialize level to `init_value`,
    or minimum of `init_value` and `level`,
    if already initialized.
    *)
    match level with
    | None -> Some init_value
    | Some level ->
        assert_level_bounds level;
        Some (min init_value level)
let dec_level = function
    (* decrement level value by 1, with minimum 1 *)
    | None -> None
    | Some level ->
        assert_level_bounds level;
        Some (max 1 (level - 1))


let expand_definition hyp expr
        ~(active_expansion: bool)
        ~(opname: string)
        ~(pfdirective: string) =
    let df = match hyp.core with
        | Defn (df, _, _, _) -> df
        | _ -> assert false
        in
    let (name, def_expr) = match df.core with
        | Operator (name, def_expr)
        | Bpragma (name, def_expr, _) -> name.core, def_expr
        | _ -> assert false
        in
    let hyp_locus = E_t.format_locus hyp in
    let expr_locus = E_t.format_locus expr in
    let msg = (
        "Hidden definition of operator `" ^ name ^ "` needs expansion " ^
        "for soundly expanding " ^ opname ^ " " ^
        "(using rigid quantification).\n" ^
        "The expansion of " ^ opname ^ " has been activated with the " ^
        pfdirective ^ " from the module `TLAPS`.\n" ^
        "The operator `" ^ name ^ "` is defined at: \n\t" ^ hyp_locus ^
        "\nand the operator `" ^ name ^ "` occurs at: \n\t" ^ expr_locus ^
        "\nUsing the proof directive `AutoUSE` from " ^
        "the module `TLAPS`, or `BY DEF " ^ name ^
        "` is expected to avoid this error.\n"
        ) in
    if (not active_expansion) then
        begin
        (Util.eprintf ~at:expr "%s" msg);
        failwith msg
        end;
    Util.eprintf ~at:expr ~prefix:"[INFO]: "
        "Auto-expanding the definition of operator:  %s\n" name;
    match expr.core with
        | Apply ({core=Ix n}, args) ->
            let op_expr = Subst.app_expr (Subst.shift n) def_expr in
            let new_core = Subst.normalize op_expr args in
            new_core @@ expr
        | Ix n ->
            let e_ = Subst.app_expr (Subst.shift n) def_expr in
            e_.core @@ expr
        | _ -> assert false


class expansion =
    object (self: 'self)
    inherit [int option] Visit.map_visible_hyp as super

    val mutable active_expansion: bool = false
    val mutable _expand_enabled: bool = false
    val mutable _expand_cdot: bool = false
    (* The expression belongs to a module that is being instantiated: a
    substitution is applied to the result. Otherwise the expression is a
    proof obligation. *)
    val mutable _instantiation: bool = false
    (* A parameter of unknown level that is declared at this position of
    the context or after it is the parameter of a `LAMBDA` within an
    argument of an operator that is not expanded: see `unexpanded`. *)
    val mutable _benign_from: int = max_int
    val memo = E_evaluation.new_memo ()

    method expand
            (cx: E_t.ctx)
            (e: E_t.expr)
            ~(expand_enabled: bool)
            ~(expand_cdot: bool)
            ~(autouse: bool)
            ~(instantiation: bool) =
            (* calling with `autouse=false` is useful for
            invoking the soundness checks *)
        active_expansion <- autouse;
        _expand_enabled <- expand_enabled;
        _expand_cdot <- expand_cdot;
        _instantiation <- instantiation;
        _benign_from <- max_int;
        let level = None in
        let scx = (level, cx) in
        self#expr scx e

    method private names =
        match (_expand_enabled, _expand_cdot) with
        | (false, false) -> assert false
        | (true, false) -> (
                "the operator `ENABLED`",
                "`ExpandENABLED` proof directive")
        | (false, true) -> (
                "the operator `\\cdot`",
                "`ExpandCdot` proof directive")
        | (true, true) -> (
                "the operators `ENABLED` and `\\cdot`",
                "the proof directives `ExpandENABLED` and `ExpandCdot`")

    (* A wrapper, see `Expr.Wrapper`.

    The wrapper has been produced by an earlier call (for a definition of
    an instantiated module, or for an earlier unit of the module that is
    being instantiated now), and occurs here in a definition that this call
    has expanded, or directly. It is first brought to a form that the other
    cases and `lambdify_action_operators` can read:

    - in a proof obligation, to a clean wrapper;
    - in a module that is being instantiated, to a settled wrapper: the substitution has not been applied yet, so
      a variable of the module that the wrapper would have to bind (after
      an operator has been applied to an argument that mentions variables)
      must become a parameter of a wrapper;

    or else to the operator itself, which is then treated as any `ENABLED`
    or `\cdot`.

    A wrapper that remains is not opaque: in the scope of `ENABLED` or
    `\cdot` its body is evaluated in the states that the operators around
    it bind. The definitions in the body are expanded as if the wrapper
    were not there (the positions in a clean or settled wrapper are those
    of the wrapper itself, except under a prime in the second argument of
    `\cdot`, where the level decreases as for any prime), and
    `lambdify_action_operators` then renames the variables in the body.
    Outside such a scope the body is visited too: a wrapper inside it can
    have been written with the operator. The functions are those of
    `Expr.Wrapper_normal`. *)
    method private wrapper ((_, cx) as scx) e (w: E_wrapper.t) =
        let again e = self#expr scx (E_levels.recompute_level cx e) in
        if not w.shifted then
            e
        else if _instantiation then begin
            if E_wrapper_normal.is_settled cx e then
                self#wrapper_body scx e w
            else
                again (E_wrapper.to_operator w e)
        end else begin
            let e = E_wrapper_normal.normalize cx e in
            let e = E_levels.recompute_level cx e in
            match E_wrapper.of_expr e with
            | None -> self#expr scx e
            | Some w ->
                self#check_wrapper_parameters cx e w;
                self#wrapper_body scx e w
        end

    (* A clean wrapper of a proof obligation is about to be replaced by a
    quantifier. This is correct for the constant values of the identifiers
    in its body only. A parameter of a `LAMBDA` around the wrapper can be
    given any argument by the operator that the `LAMBDA` is an argument of
    (`Op(LAMBDA u:  I!D(u))` with `Op(F(_)) == F(x')`), so it must not occur
    in the body: the same error as for a parameter in the scope of `ENABLED`
    or `\cdot` themselves. *)
    method private check_wrapper_parameters cx e w =
        let replaced =
            if w.E_wrapper.enabled then _expand_enabled else _expand_cdot in
        let benign = _benign_from in
        if replaced then
            ignore (E_rigid.exists_free_identifier cx e
                (fun cx n occurrence ->
                    match (T.get_val_from_id cx n).core with
                    | Fresh (op_name, _, Unknown, _)
                            when (Deque.size cx - n) < benign ->
                        let msg = (
                            "Declared operator `" ^ op_name.core ^
                            "` has unknown level and occurs within " ^
                            "`ENABLED` or `\\cdot` of a definition of an " ^
                            "instantiated module, where it would have to " ^
                            "be a constant for expanding these operators. " ^
                            "It is the parameter of a `LAMBDA`; expanding " ^
                            "the operator that the `LAMBDA` is an " ^
                            "argument of is expected to avoid this error.") in
                        Util.eprintf ~at:occurrence "%s" msg;
                        failwith msg
                    | _ -> false))

    method private wrapper_body (level, cx) e w =
        let cx = E_wrapper.context cx w in
        let body = self#new_scope (fun () -> self#expr (level, cx) w.body) in
        E_wrapper.with_body e body

    (* Visit the argument of `ENABLED` or `\cdot`, or the body of a wrapper.
    A parameter of a `LAMBDA` that is harmless for the operators around
    the `LAMBDA` (`_benign_from`) is not harmless for an operator inside
    the `LAMBDA`, which has to bind what the parameter stands for. *)
    method private new_scope: 'a. (unit -> 'a) -> 'a = fun visit ->
        let saved = _benign_from in
        _benign_from <- max_int;
        let result = try visit () with exn ->
            _benign_from <- saved;
            raise exn in
        _benign_from <- saved;
        result

    (* Whether the application `e` of the defined operator `Ix n` has to be
    expanded because of what the operator does with an argument: the
    operator evaluates the argument within `ENABLED` or `\cdot`
    (`Expr.Evaluation`), and

    - in a proof obligation, the application is in the scope of such an
      operator, which has to bind primed variables of the argument that
      the operator binds itself;
    - in a module that is being instantiated, the argument mentions
      variables that the operator has to bind after the substitution,
      whereas the instantiated operator binds those of the substituted
      argument: `I!D(e)` is not the instance of `D(x)` then. This holds
      for an argument that is not constant where the operator evaluates it
      in a bound state, and for an action-level argument.

    The same holds if an argument is itself an operator that binds a
    parameter: nothing is known about what it is applied to. *)
    method private arguments_need_expansion cx n e =
        match e.core with
        | Apply (_, args) ->
            let positions =
                E_evaluation.arguments memo cx n (List.length args) in
            List.exists2
                (fun position arg ->
                    let level = E_levels.level_of cx arg in
                    let too_high = match position with
                        | E_evaluation.Free -> false
                        | Current -> level >= 2
                        | Bound ->
                            if _instantiation then level >= 1
                            else level >= 2 in
                    too_high || E_evaluation.binds_argument memo cx arg)
                positions args
        | _ -> false

    method expr (((level: int option), cx) as scx) e =
        let (opname, pfdirective) = self#names in
        let expand_def hyp expr = expand_definition
            hyp expr
            ~active_expansion:active_expansion
            ~opname:opname
            ~pfdirective:pfdirective
            in
        match E_wrapper.of_expr e with
        | Some w -> self#wrapper scx e w
        | None ->
        match e.core with
        | Apply ({core=Internal Cdot} as op, [arg1; arg2]) ->
            begin match level with
                | None -> ()
                    (* outside of scope of active expansion. *)
                | Some _ ->
                    if (not _expand_cdot) then begin
                    Util.eprintf ~at:e "%s" (
                        "Nested occurrence of the operator `\\cdot` found " ^
                        "in scope of `ENABLED` when expanding `ENABLED`. " ^
                        "Using the proof directive `ExpandCdot` from " ^
                        "the module `TLAPS` is expected to avoid this error." ^
                        "For example, writing `BY ExpandCdot`.");
                    failwith "Expr.Action"
                    end;
                    assert _expand_cdot
                (* raise error if expansion of \cdot inactive *)
                (* this is a difference of a one-pass expansion before
                any expansions of operators, as compared to interleaving
                of expansions of nested operators and of definitions
                *)
                (* An alternative is to consider
                expansion of nested occurrences of `\cdot` as active
                when in the scope of an `ENABLED`. In this case,
                `init_level` unless `None` above and `not _expand_cdot`.
                *)
                (* If `not _expand_cdot`,
                then this call is from expansion of `ENABLED`,
                and in case level of `arg1` < 2,
                then sound to not expand `\cdot`. *)
            end;
            (* `arg1` *)
            (* same effect on level as `ENABLED`
            *)
            (* The value `level = 1` results from a prime.
            `\cdot` has level 2, so cannot be primed,
            but can occur as `ENABLED ( (ENABLED (A \cdot B))' )`.
            The outer `ENABLED` initializes `level = 2`, and the
            prime changes this to `level = 1`.
            *)
            (* The same algorithm works if `A \cdot B` could
            appear primed. *)
            if _expand_cdot then
                begin
                let level_arg1 = init_level level 2 in
                let scx_ = (level_arg1, cx) in
                let arg1_ = self#new_scope (fun () -> self#expr scx_ arg1) in
                (* `arg2` *)
                let level_arg2 = Some 1 in
                    (* could be optimized by tracking presence of
                    unprimed variables *)
                let scx_ = (level_arg2, cx) in
                let arg2_ = self#new_scope (fun () -> self#expr scx_ arg2) in
                (* result *)
                Apply (op, [arg1_; arg2_]) @@ e
                end
            else
                begin
                let arg1_ = self#expr scx arg1 in
                let arg2_ = self#expr scx arg2 in
                Apply (op, [arg1_; arg2_]) @@ e
                end
        | Apply ({core=Internal ENABLED} as op, [arg]) ->
            begin match level with
                | None -> ()
                | Some _ ->  (* see comments for `\cdot` *)
                    if (not _expand_enabled) then begin
                    Util.eprintf ~at:e "%s" (
                        "Nested occurrence of the operator `ENABLED` found " ^
                        "in scope of `\\cdot` when expanding `\\cdot`. " ^
                        "Using the proof directive `ExpandENABLED` from " ^
                        "the module `TLAPS` is expected to avoid this error." ^
                        "For example, writing `BY ExpandENABLED`.");
                    failwith "Expr.Action"
                    end;
                    assert _expand_enabled
                    (* If `not _expand_enabled`,
                    then this call is from expansion of `\cdot`,
                    and in case not in unprimed scope and `arg` of level 2,
                    then sound to not expand `ENABLED`.
                    *)
            end;
            if _expand_enabled then
                begin
                let level_arg = init_level level 2 in
                let scx_ = (level_arg, cx) in
                let arg_ = self#new_scope (fun () -> self#expr scx_ arg) in
                Apply (op, [arg_]) @@ e
                end
            else
                begin
                let arg_ = self#expr scx arg in
                Apply (op, [arg_]) @@ e
                end
        | Apply ({core=Internal Prime} as op, [arg]) ->
            let level_arg = dec_level level in
            let scx_ = (level_arg, cx) in
            let arg_ = self#expr scx_ arg in
            Apply (op, [arg_]) @@ e
        | Apply ({core=Internal UNCHANGED} as op, [arg]) ->
            let level_arg = dec_level level in
            let scx_ = (level_arg, cx) in
            let arg_ = self#expr scx_ arg in
            Apply (op, [arg_]) @@ e
        | Sub (modal_op, action, subscript) ->
            let level_action = level in
            let scx_ = (level_action, cx) in
            let action_ = self#expr scx_ action in
            (* count as prime *)
            let level_subscript = dec_level level in
            let scx_ = (level_subscript, cx) in
            let subscript_ = self#expr scx_ subscript in
            (* result *)
            Sub (modal_op, action_, subscript_) @@ e
        | Apply ({core=Ix n}, _)
        | Ix n ->
            assert (n >= 1);
            let hyp = E_t.get_val_from_id cx n in
            (* The arguments of an operator that is not expanded are
            visited: they can contain `ENABLED` and `\cdot`, also outside
            the scope of such an operator, and identifiers that must not
            occur in such a scope. *)
            let visit_arguments scx e =
                match e.core with
                | Apply (op, args) ->
                    Apply (op, List.map (self#expr scx) args) @@ e
                | _ -> e in
            let expand () =
                let e_ = expand_def hyp e in
                let e_ = noprops e_.core in
                (* The definition has been expanded to its original body,
                where `WF` and `SF` have not been replaced yet, see
                `lambdify`. *)
                let e_ =
                    if _instantiation && _expand_enabled then
                        E_tla_norm.expand_fairness ((), cx) e_
                    else
                        e_ in
                let e_ = E_levels.rm_expr_level cx e_ in
                let e_ = E_levels.compute_level cx e_ in
                self#expr scx e_ in
            let for_arguments = match hyp.core with
                | Defn ({core=Operator _ | Bpragma _}, _, _, _) ->
                    (_instantiation || level <> None)
                    && self#arguments_need_expansion cx n e
                | _ -> false in
            begin match level with
            | None ->
                if for_arguments then expand () else visit_arguments scx e
            | Some level_bound -> begin
                E_levels.assert_has_correct_level e;
                let e_level = E_levels.get_level e in
                match hyp.core with
                | Fresh (op_name, shape, Unknown, _) ->
                    (* A parameter of unspecified expression level occurs
                    in a scope where operators may need expansion
                    (depending on their expression level).

                    In a module that is being instantiated this is a
                    parameter of the definition (or of a `LAMBDA` in it).
                    It remains in the wrapper where it is written, with
                    its prime if it has one, so that the wrapper has the
                    meaning of the operator for every argument.

                    In a proof obligation it is a parameter of a `LAMBDA`.
                    The replacement by quantifiers is not correct for all
                    arguments of the `LAMBDA`, unless the `LAMBDA` is
                    itself within an argument of an operator of level
                    less than the bound. *)
                    if _instantiation
                            || (Deque.size cx - n) >= _benign_from then
                        visit_arguments scx e
                    else begin
                        let arity = E_t.shape_to_arity shape in
                        let msg = (
                            "Declared operator `" ^ op_name.core ^
                            "` has unknown level and occurs within the " ^
                            "scope of `ENABLED` or `\\cdot` where " ^
                            "soundness requires expanding expressions " ^
                            "of level >= " ^ (string_of_int level_bound) ^
                            ".\n" ^
                            "If a constant operator is substituted for " ^
                            "this operator, then the expression that " ^
                            "results from applying " ^
                            "this declared operator has expression level " ^
                            (string_of_int e_level) ^
                            ".\n May need expansion. " ^
                            "A declared operator cannot be expanded.\n" ^
                            "The operator `" ^ op_name.core ^
                            "` is declared at:\n" ^ (format_locus hyp) ^
                            "\n and has arity: " ^ (string_of_int arity)
                            )
                            in
                        Util.eprintf ~at:e "%s" msg;
                        failwith msg
                    end
                | _ ->
                if (e_level >= level_bound) then
                    (* expand *)
                    begin
                    assert (e_level <= 2);
                    match hyp.core with
                        | FreshTuply _
                        | Fact _ -> assert false
                        | Flex _  -> assert (e.core = Ix n); e
                        | Fresh (op_name, shape, kind, _) ->
                            (* Note: Even if the declared operator
                            has lower level than the level of expression `e`,
                            we cannot expand the operator in the expression,
                            because this is a declared operator.
                            *)
                            let arity = E_t.shape_to_arity shape in
                            let op_level = E_levels.kind_to_level kind in
                                (* `kind <> Unknown`: see the case above *)
                            let msg = (
                                "The expression that results from applying " ^
                                "the declared operator `" ^
                                op_name.core ^ "` has expression level " ^
                                (string_of_int e_level) ^ " within the " ^
                                "scope of `ENABLED` or `\\cdot` where " ^
                                "soundness requires expanding expressions " ^
                                "of level >= " ^ (string_of_int level_bound) ^
                                ". A declared operator cannot be expanded.\n" ^
                                "The operator `" ^ op_name.core ^
                                "` is declared at:\n" ^ (format_locus hyp) ^
                                "\n and has level: " ^
                                (string_of_int op_level) ^
                                "\n and arity: " ^ (string_of_int arity)
                                )
                                in
                            Util.eprintf ~at:e "%s" msg;
                            failwith msg
                                (* because:
                                    assert (e_level < level_bound) *)
                        | Defn _ ->
                            expand ()
                    end
                else if for_arguments then
                    expand ()
                else
                    self#unexpanded scx e visit_arguments
                end
            end
        | _ -> super#expr scx e

    (* An identifier or an application of level less than the bound, in the
    scope of `ENABLED` or `\cdot`. Its arguments are visited with the same
    bound: an argument that the operator ignores can have any level, and an
    argument can hide a parameter of unknown level (the level of `S(p)` is
    computed as if the parameter `p` were a constant). A `LAMBDA` within an
    argument is used by the operator at a level less than the bound, so its
    own parameters are not a concern. *)
    method private unexpanded ((_, cx) as scx) e visit_arguments =
        let saved = _benign_from in
        _benign_from <- min saved (Deque.size cx);
        let e_ = try visit_arguments scx e with exn ->
            _benign_from <- saved;
            raise exn in
        _benign_from <- saved;
        e_
end


let expand ?(instantiation=false) cx e
        ~(expand_enabled: bool)
        ~(expand_cdot: bool)
        ~(autouse: bool) =
    (* Expand definitions with one traversal of the syntax tree,
    by propagating the least level of expressions that need to be
    expanded. `ENABLED` sets this to `min(current, 2)`,
    same for the first argument of `\cdot`,
    the second argument of `\cdot` sets this to 1, and
    `prime` reduces the level to 1 by `max(current - 1, 1)`.
    *)
    let visitor = new expansion in
    visitor#expand cx e
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot
        ~autouse:autouse
        ~instantiation:instantiation
