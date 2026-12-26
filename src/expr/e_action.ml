(* Rewriting of `ENABLED` and `\cdot`. See the interface.


References
==========

[1] Leslie Lamport, Specifying Systems, Addison-Wesley, 2002
    https://lamport.azurewebsites.net/tla/book.html
*)
open Ext
open Property

module Subst = E_subst
module T = E_t
open E_t
module Visit = E_visit


type set = (string, unit) Hashtbl.t
(* Names of fresh constants, with the position in the context of the
declaration of the variable that each of them replaces. *)
type fresh_set = (string, int) Hashtbl.t
type bounds = (fresh_set * int) option
let param_name = "r#"
let enabled_cdot_to_op_name op =
    match op with
    | Internal ENABLED -> E_wrapper.enabled_name
    | Internal Cdot -> E_wrapper.cdot_name
    | _ -> assert false


let expand_propositional_action_operators e =
    (* Expand the operators `UNCHANGED`, `[A]_v`, `<<A>>_v`
    by calling the function `Expr.Tla_norm.rewrite_unch` that
    rewrites `UNCHANGED` using prime and propositional logic.
    *)
    match e.core with
    | Apply ({core=Internal Builtin.UNCHANGED}, [a]) ->
        E_tla_norm.rewrite_unch a
    | Sub (Box, a, b) ->
        begin
            let op = Internal Builtin.Disj @@ e in
            let unchanged = E_tla_norm.rewrite_unch b in
            let args = [a; unchanged] in
            Apply (op, args) @@ e
        end
    | Sub (Dia, a, b) ->
        begin
            let op = Internal Builtin.Conj @@ e in
            let unchanged = E_tla_norm.rewrite_unch b in
            let changed =
                let op = Internal Builtin.Neg @@ e in
                Apply (op, [unchanged]) @@ e in
            let args = [a; changed] in
            Apply (op, args) @@ e
        end
    | _ ->
        Util.eprintf ~at:e "unexpected action operator to expand\n";
        assert false


let var_to_fresh
        (nesting: int)
        (name: string):
            string =
    (* Return a fresh identifier for a constant bound by `\E`. *)
    assert (nesting >= 0);
    (* "enabled" is used here both for constants bound by quantifiers
    that are introduced for representing `ENABLED`, and
    for constants bound by quantifiers that are introduced for
    representing `\cdot`.
    *)
    name ^ "#" ^ (string_of_int nesting)


let flex_to_fresh_opaque
        (nesting: int)
        (cx: T.ctx)
        (e: expr)
        (h: fresh_set):
            expr =
    (* Return fresh constant as `Opaque`, if `e` references a variable.
    Store the name of the fresh constant in `h`.

    Different variables can have the same name, for example a variable bound
    by `\EE` in an expanded definition, and a variable in an argument of the
    defined operator. The position of the declaration tells them apart.
    *)
    assert (nesting >= 1);
    let n = match e.core with
        | Ix n -> assert (n >= 1); n
        | _ -> assert false
        in
    let hyp = T.get_val_from_id cx n in
    match hyp.core with
        | Flex name ->
            let fresh = var_to_fresh nesting name.core in
            let position = Deque.size cx - n in
            let fresh = match Hashtbl.find_opt h fresh with
                | Some other when other <> position ->
                    fresh ^ "#" ^ (string_of_int position)
                | _ -> fresh in
            Hashtbl.replace h fresh position;
            Opaque fresh @@ e
        | Fact _ -> assert false
        | _ -> e


class check_arity =
    object (self: 'self)
    inherit [unit] Visit.iter_visible_hyp as super

    method expr (((), cx) as scx) e =
        match e.core with
        | Apply ({core=Internal Cdot}, [arg]) ->
            (match arg.core with
                | Lambda _ -> ()
                | _ ->
                    E_t.print_cx cx;
                    print_string (E_fmt.string_of_expr cx arg);
                    assert false)
        | _ -> super#expr scx e
end


class commute_exists_disjunction =
    object (self: 'self)
    inherit [unit] Visit.map_visible_hyp as super

    method expr (((), cx) as scx) e =
        match e.core with
        | Quant (Exists, bounds, expr) ->
            begin match expr.core with
            | List (Or, exprs) ->
                let exprs_ = List.map
                    (fun x -> Quant (Exists, bounds, x) @@ e) exprs in
                let e_ = List (Or, exprs_) @@ expr in
                self#expr scx e_
            | Apply ({core=Internal Disj} as op, exprs) ->
                assert ((List.length exprs) = 2);
                let exprs_ = List.map
                    (fun x -> Quant (Exists, bounds, x) @@ e) exprs in
                let e_ = Apply (op, exprs_) @@ expr in
                self#expr scx e_
            | _ -> super#expr scx e end
        | _ -> super#expr scx e
end


let commute_exists_disjunction cx expr =
    let visitor = new commute_exists_disjunction in
    visitor#expr ((), cx) expr


let mk_lambda_signature
        (fresh_names: string list):
            (Util.hint * shape) list =
    let mk_parameter name =
        let h = noprops name in
        let shp = Shape_expr in
        (h, shp) in
    List.map mk_parameter fresh_names


let make_lambda
    (fresh_names: string list)
    (expr: expr):
        expr =
    if (List.length fresh_names) = 0 then begin
        (* quantify over a constant that does not occur in `expr`,
        to in all cases return a `Lambda` (with nonempty signature).
        Returning a `Lambda` signifies that lambdification has occurred.

        `expr` may include operators that could be substituted by variables.

        Currently, this case would raise an error in definition expansion.
        The case of length 0 means that no variables have been bound in `expr`,
        so it would be sound to not raise errors for occurrences of operators.

        (Also, for the case of instantiation, if the variables bound in `expr`
        could not occur in expressions substituted for operators within the
        instantiating module, then it would be sound to not raise errors for
        operators in definition expansion.)

        Using a `Lambda` in the case of length 0 signifies that if variables
        occur in operator substitutions, binding and replacement by quantifiers
        would be needed.

        Returning in all cases a `Lambda` reduces the number of pattern cases
        needed for detecting lambdified forms.
        *)
        let temp_names = [E_wrapper.unshifted; param_name ^ "0"] in
        let signature = mk_lambda_signature temp_names in
        let core = Lambda (signature, expr) in
        noprops core
            (* when binding primed variables before instantiation,
            this trasformation occurs even when `ExpandENABLED` and
            `ExpandCdot` are not given by the user.

            So the operators `ENABLED` and `\cdot` remain then in place
            even if there are no primed/unprimed variable occurrences to bind,
            because lambdification keeps the operators until
            replacement by quantification, which is active only if
            `ExpandENABLED` or `ExpandCdot` are given by the user.
            *)
        end
    else begin
        let temp_names = E_wrapper.unshifted :: fresh_names in
            (* `E_wrapper.unshifted` used to avoid double index shifts in
            `shift_indices_after_lambdify` *)
        let signature = mk_lambda_signature temp_names in
        let core = Lambda (signature, expr) in
        noprops core
    end


let lambdify_action_operator
        (op: expr)
        (fresh_names: string list)
        (expr: expr):
            expr_ =
    begin match op.core with
        | Internal (ENABLED | Cdot) -> ()
        | _ -> assert false
    end;
    let lambda_expr = make_lambda fresh_names expr in
    let core = Apply (op, [lambda_expr]) in
    core


class shift_indices_after_lambdify =
    object (self: 'self)
    inherit Subst.map_visible_hyp as super

    method expr
            (s: Subst.sub)
            (oe: expr):
                expr =
        match oe.core with
        | Apply ({core=Internal (ENABLED | Cdot)} as op,
                [{core=Lambda ((nm, _) :: signature, expr)}])
                    when nm.core = E_wrapper.unshifted ->
            let n = List.length signature in
            assert (n >= 1);
            (* First `s`, which accounts for what is around this `LAMBDA`,
            then the shift for its parameters. In the other order, an
            identifier that is bound between two such `LAMBDA`s (by a
            quantifier between two nested `ENABLED`, for example) is
            shifted as if it were declared outside the outer one: `s`
            leaves the index of that identifier unchanged, but not the
            same index plus `n`. *)
            let s = Subst.compose (Subst.shift n) s in
            let expr_ = self#expr s expr in
            let lambda = Lambda (signature, expr_) in
            let expr_ = noprops lambda in
            let core = Apply (op, [expr_]) in
            noprops core
        | Apply ({core=Internal (ENABLED | Cdot)},
                [{core=Lambda _}]) ->  (* avoid duplicating index shifts *)
            oe
        | Apply ({core=Internal (ENABLED | Cdot)}, _) -> assert false
        | _ -> super#expr s oe
end


let shift_indices_after_lambdify (e: expr): expr =
    (* Wraps the class `shift_indices_after_lambdify`. *)
    let visitor = new shift_indices_after_lambdify in
    let s = Subst.shift 0 in
    visitor#expr s e


let normalize_lambda_signature signature_ used_identifiers =
    let mk_id name i = name ^ "_" ^ (string_of_int i) in
    let taken: set = Hashtbl.create 16 in  (* names in this signature *)
    let map_id (p, _) =
        let (name, depth) = match (String.split_on_char '#' p.core) with
            | [name; depth]
            | [name; depth; _] -> (name, depth)
            | _ -> assert false in
        let f i =
            let id = mk_id name i in
            List.mem id used_identifiers || Hashtbl.mem taken id in
        let i = ref (int_of_string depth) in
        while (f !i) do
            i := !i + 1
        done;
        Hashtbl.replace taken (mk_id name !i) ();
        mk_id name !i in
    let names = List.map map_id signature_ in
    mk_lambda_signature names


class normalize_lambda_param_names =
    (* Rename the bound variables using indexing by position in signature.

    This renaming is applied after anonymization to ensure that the names
    collected in `Lambda` signatures match the opaque names introduced in
    place of primed occurrences of `VARIABLES`.

    When using only lambdification (without replacement by quantifiers),
    this parameter name normalization is sound for occurrences of `ENABLED`
    and `\cdot` that are not nested.
    *)
    object (self: 'self)
    inherit [unit] Visit.map_visible_hyp as super

    val mutable _used_identifiers: string list = []

    method config used_identifiers =
        _used_identifiers <- used_identifiers

    method expr
            (((), (cx: T.ctx)) as scx)
            (e: expr):
                expr =
        match e.core with
        | Apply ({core=Internal (ENABLED | Cdot)} as op,
                [{core=Lambda (signature, expr)}]) ->
            let (fst, _) = List.hd signature in
            assert (fst.core <> E_wrapper.unshifted);
            let expr_ = self#expr scx expr in
            let signature = normalize_lambda_signature
                signature _used_identifiers in
            let lambda = Lambda (signature, expr_) in
            let expr_ = noprops lambda in
            (* without renaming, even without coalescing,
            the operator `ENABLED` is unsupported by first-order backends.
            *)
            let op_name = enabled_cdot_to_op_name op.core in
                (* This substitution also ensures arity correctness of
                applications of the operator `Internal Cdot`.
                Otherwise, errors would be raised at assertions about arity.
                *)
            let op = Opaque op_name @@ op in
            let core = Apply (op, [expr_]) in
            noprops core
        | Apply ({core=Internal (ENABLED | Cdot)}, _) -> assert false
        | _ -> super#expr scx e
end


(* Binding or lambdification step  --->  Replacement by quantifiers step *)


class lambdify_action_operators =
    object (self: 'self)
    inherit [bounds * bounds] Visit.map_visible_hyp as super

    val mutable _lambdify_enabled: bool = false
    val mutable _lambdify_cdot: bool = false
    val mutable _used_identifiers: string list = []
    (* The expression belongs to a module that is being instantiated, see
    `Expr.Expand_defs`. *)
    val mutable _instantiation: bool = false
    (* The size of the context of the whole expression. *)
    val mutable _base: int = 0

    (* This class does not introduce quantifiers, it only binds occurrences
    of variables in the scope of primes within `ENABLED` and the first
    argument of `\cdot`, and outside primes within the second argument of
    `\cdot`. The bound occurrences are represented as fresh identifiers,
    bound as `LAMBDA` parameters
    (in a traversal of the syntax graph, these parameters would be declared
    in the context as `Fresh` with kind `Constant`).

    The `LAMBDA` is introduced fresh, as the argument of `ENABLED`,
    which is thus used as a second-order operator. In effect, the `ENABLED` is
    replaced with an (unexpanded) reference to the following first-order
    operator `ApplyE` that takes a single operator argument `Op` of
    unspecified arity >= 1, and quantifies existentially its parameters:

    (For the case of arity 0 (no primed variables in `ENABLED`, or
    no primed variables in the first argument of `\cdot` and no unprimed
    variables in the second argument of `\cdot`), the `ENABLED` or `\cdot`
    can be eliminated from the syntax graph.)

    ```tla
    ApplyE(Op(_, _, ...)) = \E c1, c2, ...:  Op(c1, c2, ...)
    ```

    This arrangement of the two steps as binding of primed variables
    / lambdification (in effect alpha-conversion of primed variables) and
    quantification (in effect beta-reduction, when viewed as applying
    `ENABLED` to the `LAMBDA` argument) formalizes the transformation,
    and allows for moving the lambdification earlier, to apply it before
    instantiation (flattening of instance statements in `Module.Elab`.

    Lambdification before substitutions performed by instantiation is
    described in [1] for defining the meaning of instantiation
    (in particular of `ENABLED`, `\cdot`, and `-+->`
    when instantiating a module). `-+->` is introduced in Section 10.7
    (page 156), defined in Section 16.2.4 (page 314), and replaced by
    formula (17.8) before substitution (Section 17.8, page 337).
    `Module.Elab` rejects that operator instead of performing the
    replacement.

    The step that was shifting of indices, and the introduction of quantifiers
    need not be performed in one graph traversal. The shifting of indices is
    necessary to complete the lambdification, and forms a separate traversal
    only for reasons of efficiency (namely to reduce time complexity from
    quadratic to linear). So shifting of indices is performed as the last
    step of lambdification, without replacing `ENABLED` and `LAMBDA` by
    quantifiers (`Quant(Exists, ...)`).

    Replacement by quantifiers is described as a separate step in [1],
    and is performed in this way, after instantiation (substitutions)
    takes place, and after expanding all definitions as needed for soundness.

    Note that lambdification cannot occur without expansion of definitions,
    so the relevant soundness checks need to be performed before instantiation,
    and in all cases (so also when `ExpandENABLED` and `ExpandCdot` are not
    given by the user, which answers the question of whether ensuring soundness
    requires performing any soundness checks in all cases, even if
    substitutivity of operators is taken into account correctly for coalescing).

    The auto-expansion of definitions need not occur in all cases,
    but if not, then the soundness checks will raise an error before
    instantiation. The user will then need to provide the directive
    `AutoUSE`, even if the user does not provide `ExpandENABLED` or
    `ExpandCdot`. Rephrased, the user may need to expand definitions
    (and one way is to invoke `AutoUSE`) for lambdification, and not for
    replacement of `ENABLED` and `\cdot` by quantification.

    The quantification step then reduces to a single graph traversal that
    replaces all occurrences of `Apply({core=Internal ENABLED},
    [{core=Lambda (sig, expr)}])` with `Quant (Exists, bounds, expr)`.

    The lambdification step transforms an expression with `ENABLED` or
    `\cdot` to a constant-level expression, even without quantification.
    This change of expression level simplifies reasoning,
    because the `ENABLED` and `\cdot` from that point further could be
    regarded as constant operators.
    *)

    method expand
            (cx: T.ctx)
            (e: expr)
            ~(lambdify_enabled: bool)
            ~(lambdify_cdot: bool)
            ~(used_identifiers:string list)
            ~(instantiation: bool):
                expr =
        _lambdify_enabled <- lambdify_enabled;
        _lambdify_cdot <- lambdify_cdot;
        _used_identifiers <- used_identifiers;
        _instantiation <- instantiation;
        _base <- Deque.size cx;
        let e_ =
            let scope = (None, None) in
            self#expr (scope, cx) e in
        let e_ = shift_indices_after_lambdify e_ in
        let e_ = E_anon.anon#expr ([], cx) e_ in
        let e_ =
            let visitor = new normalize_lambda_param_names in
            visitor#config used_identifiers;
            visitor#expr ((), cx) e_ in
        e_

    method expr (((a, b), cx) as scx) e =
        let get_depth = function
            | None -> 0
            | Some (_, depth) -> depth in
        let a_depth = get_depth a in
        let b_depth = get_depth b in
        let inscope = ((a, b) <> (None, None)) in
        assert (a_depth >= 0);
        assert (b_depth >= 0);
        assert ((not inscope) || a_depth <> b_depth);
        let depth = max a_depth b_depth in
        assert (depth >= 0);
        let depth_ = depth + 1 in
        assert (depth_ >= 1);
        let make_pair h = Some (h, depth_)
            in
        let recurse_ a b = function
            | None -> []
            | Some arg ->
                let scope = (a, b) in
                [self#expr (scope, cx) arg] in
        let expand arg1 arg2 op =
            let h: fresh_set = Hashtbl.create 16 in
                (* same set used for both arguments of `\cdot`,
                so that no need to compute a union of two sets
                that would result from recursing for the two arguments
                of `\cdot`.
                *)
            let t = make_pair h in
            let arg1_ = recurse_ a t arg1 in
            let arg2_ = recurse_ t b arg2 in
            let fresh_names = E_visit.set_to_list h in
            let expr = match arg1_, arg2_ with
                | [arg1_], [] -> arg1_
                | [arg1_], [arg2_] ->
                    (* The two arguments of `\cdot` are kept apart: what
                    is not replaced by a parameter is evaluated in
                    different states in them. *)
                    noprops (Tuple [arg1_; arg2_])
                | _ -> assert false in
            let core = lambdify_action_operator op fresh_names expr in
            core @@ e  (* properties of `e` used because `op` below
                (`ENABLED` or `\cdot`) remains after lambdification.
                The operator is replaced when replacing by quantification.
                At that replacement `noprops` is used to annotate the
                quantifier syntax nodes.
                *)
            in
        match E_wrapper.of_expr e with
        | Some w ->
            (* A wrapper from an earlier call. `Expr.Expand_defs` has
            made sure that it is clean or settled, so that each part of its
            body is evaluated where the wrapper is, with respect to the
            operators around it: outside their scope no variable of the
            body is bound, and within it the variables are bound as they
            are anywhere else in the scope. The body can contain `ENABLED`
            and `\cdot` themselves (a wrapper in it that was not clean). *)
            if w.shifted then begin
                let cx = E_wrapper.context cx w in
                let body = self#expr ((a, b), cx) w.body in
                E_wrapper.with_body e body
            end else
                e
        | None ->
        match e.core with
        | Apply ({core=Internal ENABLED} as op, [arg1])
                when _lambdify_enabled ->
            expand (Some arg1) None op
        | Apply ({core=Internal Cdot} as op, [arg1; arg2])
                when _lambdify_cdot ->
            expand (Some arg1) (Some arg2) op
        | Apply ({core=Internal ENABLED}, _) when inscope ->
            (* Expansion of definitions is expected to have raised error
            for this case. *)
            assert ((not _lambdify_enabled) && (_lambdify_cdot));
            Util.eprintf ~at:e "%s" (
                "Nested occurrence of the operator `ENABLED` found " ^
                "in scope of `\\cdot` when expanding `\\cdot`. " ^
                "Using the proof directive `ExpandENABLED` from " ^
                "the module `TLAPS` is expected to avoid this error." ^
                "For example, writing `BY ExpandENABLED`.");
            failwith "Expr.Action"
        | Apply ({core=Internal Cdot}, _) when inscope ->
            (* Expansion of definitions is expected to have raised error
            for this case. *)
            assert ((not _lambdify_cdot) && (_lambdify_enabled));
            Util.eprintf ~at:e "%s" (
                "Nested occurrence of the operator `\\cdot` found " ^
                "in scope of `ENABLED` when expanding `ENABLED`. " ^
                "Using the proof directive `ExpandCdot` from " ^
                "the module `TLAPS` is expected to avoid this error. " ^
                "For example, writing `BY ExpandCdot`.");
            failwith "Expr.Action"
        | Apply ({core=Internal Prime} as op, [arg]) -> begin
            let arg_ =
                let scope = (b, None) in
                self#expr (scope, cx) arg in
            match b with
            | None -> Apply (op, [arg_]) @@ e
            | _ ->
                (* The variables in `arg_` that the operator binds have been
                replaced by symbols for constants. If nothing else can vary
                then the prime is omitted. Otherwise it stays with the rest
                of `arg_`, see `Expr.Wrapper`. *)
                let use =
                    if _instantiation then E_rigid.Before_instance _base
                    else E_rigid.Obligation in
                if E_rigid.is_rigid ~symbols:true use cx arg_ then
                    arg_
                else
                    Apply (op, [arg_]) @@ e
            end
        | Ix n -> begin match a with
            | None -> e
            | Some (h, depth) -> assert (depth >= 1);
                flex_to_fresh_opaque depth cx e h
            end
        | Apply ({core=Internal UNCHANGED}, _)
        | Sub _  (* unexpanded outside scope of `ENABLED` and `\cdot` *)
                when inscope ->
            let e_ = expand_propositional_action_operators e in
            self#expr scx e_
        | Apply ({core=Opaque name}, _) ->
            Util.eprintf ~at:e
                "Named operator `%s` unexpected after anonymization."
                name;
            assert false
        | _ -> super#expr scx e
end


class replace_action_operators_with_quantifiers =
    object (self: 'self)
    inherit [bool] Visit.map_visible_hyp as super

    val mutable _expand_enabled: bool = false
    val mutable _expand_cdot: bool = false

    method replace cx expr
            ~(expand_enabled:bool)
            ~(expand_cdot:bool) =
        _expand_enabled <- expand_enabled;
        _expand_cdot <- expand_cdot;
        self#expr (false, cx) expr

    method expr ((scope, cx) as scx) e =
        let to_expand op =
            (_expand_enabled && (op = Internal ENABLED)) ||
            (_expand_cdot && (op = Internal Cdot)) in
        let inscope = scope in  (* for readability *)
        let replace_with_quantifier op_name signature expr =
            assert ((List.length signature) >= 1);
            let fresh_names = List.map (fun (h, _) -> h.core) signature in
            let bounds = E_t.From_string.make_const_decls fresh_names in
            let scope = true in
            let cx_ =
                let lambda_hyps = List.map
                    (fun (name, shp) ->
                        Fresh (name, shp, Unknown, Unbounded) @@ name)
                    signature in
                Deque.append_list cx lambda_hyps in
            (* The wrappers are clean here (`Expr.Expand_defs`), so
            the conjunction of the two arguments of `\cdot` is its
            meaning. *)
            let expr =
                if op_name = E_wrapper.cdot_name then
                    match E_wrapper.cdot_parts expr with
                    | Some (b1, b2) -> noprops (List (And, [b1; b2]))
                    | None -> expr
                else
                    expr in
            let expr_ = self#expr (scope, cx_) expr in
            let core = Quant (Exists, bounds, expr_) in
            noprops core in
        match e.core with
        | Apply ({core=Opaque op_name},
                [{core=Lambda (signature, expr)}])
                    when _expand_enabled && (op_name = E_wrapper.enabled_name) ->
            replace_with_quantifier op_name signature expr
        | Apply ({core=Opaque op_name},
                [{core=Lambda (signature, expr)}])
                    when _expand_cdot && (op_name = E_wrapper.cdot_name) ->
            replace_with_quantifier op_name signature expr
        (* There is no case for a DEFINED operator applied to a `LAMBDA`:
        the wrappers are never bound to a definition (`Expr.Anon`), and a
        definition that happens to have a similar name (the user's, or one
        of an instantiated module, `R!EnabledWrapper`) is an ordinary
        operator, not `ENABLED`. *)
        | Apply ({core=((Internal (ENABLED | Cdot)) as op)},
                [{core=Lambda (signature, expr)}])
                    when to_expand op ->
            let op_name = enabled_cdot_to_op_name op in
            replace_with_quantifier op_name signature expr
        | Apply ({core=((Internal (ENABLED | Cdot)) as op)}, [arg])
                when to_expand op ->
            (* This pattern case corresponds to no occurrences of
            primed variables in `ENABLED`, or
            no occurrences of primed variables in the first argument of `\cdot`
            and no occurrences of unprimed variables in the second argument of
            `\cdot`.
            *)
            (* eliminate the operator `ENABLED` or `\cdot` *)
            let scope = true in
            self#expr (scope, cx) arg
        | Apply ({core=Internal ENABLED}, _) when inscope ->
            (* Expansion of definitions is expected to have raised error
            for this case. *)
            assert ((not _expand_enabled) && (_expand_cdot));
            Util.eprintf ~at:e "%s" (
                "Nested occurrence of the operator `ENABLED` found " ^
                "in scope of `\\cdot` when expanding `\\cdot`. " ^
                "Using the proof directive `ExpandENABLED` from " ^
                "the module `TLAPS` is expected to avoid this error." ^
                "For example, writing `BY ExpandENABLED`.");
            failwith "Expr.Action"
        | Apply ({core=Internal Cdot}, _) when inscope ->
            (* Expansion of definitions is expected to have raised error
            for this case. *)
            assert ((not _expand_cdot) && (_expand_enabled));
            Util.eprintf ~at:e "%s" (
                "Nested occurrence of the operator `\\cdot` found " ^
                "in scope of `ENABLED` when expanding `ENABLED`. " ^
                "Using the proof directive `ExpandCdot` from " ^
                "the module `TLAPS` is expected to avoid this error. " ^
                "For example, writing `BY ExpandCdot`.");
            failwith "Expr.Action"
        | _ -> super#expr scx e
end


let lambdify ?(instantiation=false) cx e
        ~(lambdify_enabled:bool)
        ~(lambdify_cdot:bool)
        ~(autouse:bool)
        ~(used_identifiers:string list) =
    (* Instantiation does not distribute over `ENABLED`, and hence not over
    `WF` and `SF` (Specifying Systems, Section 17.8). Expand `WF_v(A)` and
    `SF_v(A)` to their definitions in terms of `ENABLED` by calling
    `Expr.Tla_norm.expand_fairness`, so that the `ENABLED` is lambdified
    below like any other occurrence. The rewriting is an equivalence and
    leaves all other subexpressions unchanged.
    *)
    let e =
        if lambdify_enabled then
            E_tla_norm.expand_fairness ((), cx) e
        else
            e in
    let e = E_levels.rm_expr_level cx e in
    let e = E_levels.compute_level cx e in
    let e = E_expand_defs.expand ~instantiation cx e
        ~expand_enabled:lambdify_enabled
        ~expand_cdot:lambdify_cdot
        ~autouse:autouse in
    let visitor = new lambdify_action_operators in
    let e = visitor#expand cx e
        ~lambdify_enabled:lambdify_enabled
        ~lambdify_cdot:lambdify_cdot
        ~used_identifiers:used_identifiers
        ~instantiation:instantiation in
    let visitor = new check_arity in
    visitor#expr ((), cx) e;
    e


let expand_action_operators
        (cx: T.ctx)
        (e: expr)
        ~(expand_enabled: bool)
        ~(expand_cdot: bool)
        ~(autouse: bool)
        ~(used_identifiers: string list):
            expr =
    assert (expand_enabled || expand_cdot);
    (* compute expression level information *)
    let e_ = E_levels.rm_expr_level cx e in
    let e_ = E_levels.compute_level cx e_ in
    (* auto-expand definitions as needed *)
    let e_ = E_expand_defs.expand cx e_
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot
        ~autouse:autouse in
    (* replace `ENABLED` and `\cdot` with `\E` *)
    let visitor = new lambdify_action_operators in
    let e_ = visitor#expand cx e_
        ~lambdify_enabled:expand_enabled
        ~lambdify_cdot:expand_cdot
        ~used_identifiers:used_identifiers
        ~instantiation:false in
    let visitor = new replace_action_operators_with_quantifiers in
    let e_ = visitor#replace cx e_
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot in
    commute_exists_disjunction cx e_
