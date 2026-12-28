(* Expansion of the definitions that the operators `ENABLED` and `\cdot` have to
see. See the interface. *)
open Ext
open Property

open E_t


(* The scope of an expression: the least level of the definitions that have to
be expanded in it, if any. `ENABLED` and the first argument of `\cdot` set it
to 2, the second argument of `\cdot` sets it to 1, and a prime decreases it
to 1. (`\cdot` has level 2, so it cannot be primed, but it can occur as in
`ENABLED ((ENABLED (A \cdot B))')`.) *)
type scope = int option

let enter (scope: scope): scope = Some (match scope with
    | Some level -> min level 2
    | None -> 2)

let prime (scope: scope): scope =
    Option.map (fun level -> max 1 (level - 1)) scope


let refuse ~at fmt =
    Printf.ksprintf (fun msg ->
        Util.eprintf ~at "%s" msg;
        failwith msg) fmt


let refuse_nested ~at inner outer pragma =
    refuse ~at
        "Nested occurrence of the operator `%s` found in scope of `%s` when \
         expanding `%s`. Using the proof directive `%s` from the module \
         `TLAPS` is expected to avoid this error. For example, writing \
         `BY %s`." inner outer outer pragma pragma


class expansion
        ~(expand_enabled: bool)
        ~(expand_cdot: bool)
        ~(autouse: bool)
        ~(instantiation: bool) =
    object (self: 'self)
    inherit [scope] E_visit.map_visible_hyp as super

    val memo = E_evaluation.new_memo ()

    (* A parameter of unknown level that is declared at this position of
    the context or after it is the parameter of a `LAMBDA` within an
    argument of an operator that is not expanded, see `unexpanded`. *)
    val mutable benign_from: int = max_int

    method private with_benign_from: 'a. int -> (unit -> 'a) -> 'a =
        fun position visit ->
            let saved = benign_from in
            benign_from <- position;
            Timeout.protect visit ~finally:(fun () -> benign_from <- saved)

    (* Visit the argument of `ENABLED` or `\cdot`, or the body of a wrapper.
    A parameter of a `LAMBDA` that is harmless for the operators around
    the `LAMBDA` is not harmless for an operator inside the `LAMBDA`, which
    has to bind what the parameter stands for. *)
    method private argument scope cx e =
        self#with_benign_from max_int (fun () -> self#expr (scope, cx) e)

    (* A wrapper has been produced by an earlier call (for a definition of an
    instantiated module, or for an earlier unit of the module that is being
    instantiated now), and occurs here in a definition that this call has
    expanded, or directly. It is first brought to a form that the other
    cases and `Expr.Action` can read (`Expr.Wrapper_normal`):

    - in a proof obligation, to a clean wrapper;
    - in a module that is being instantiated, to a settled wrapper: the
      substitution has not been applied yet, so a variable of the module that
      the wrapper would have to bind (after an operator has been applied to
      an argument that mentions variables) must become a parameter of a
      wrapper;

    or else to the operator itself, which is then treated as any `ENABLED`
    or `\cdot`.

    A wrapper that remains is not opaque: in the scope of `ENABLED` or
    `\cdot` its body is evaluated in the states that the operators around
    it bind. The definitions in the body are expanded as if the wrapper
    were not there. (The positions in a clean or settled wrapper are those
    of the wrapper itself, except under a prime in the second argument of
    `\cdot`, where the level decreases as for any prime.) `Expr.Action` then
    renames the variables in the body. Outside such a scope the body is
    visited too: a wrapper inside it can have been written with the
    operator. *)
    method private wrapper ((scope, cx) as scx) e (w: E_wrapper.t) =
        let body e (w: E_wrapper.t) =
            E_wrapper.with_body e
                (self#argument scope (E_wrapper.context cx w) w.body) in
        if not w.shifted then
            e
        else if instantiation then begin
            if E_wrapper_normal.is_settled cx e then
                body e w
            else
                self#expr scx (E_levels.recompute_level cx
                    (E_wrapper.to_operator w e))
        end else begin
            let e = E_wrapper_normal.normalize cx e in
            let e = E_levels.recompute_level cx e in
            match E_wrapper.of_expr e with
            | None -> self#expr scx e
            | Some w ->
                self#check_wrapper_parameters cx e w;
                body e w
        end

    (* A clean wrapper of a proof obligation is about to be replaced by a
    quantifier. This is correct for the constant values of the identifiers
    in its body only. A parameter of a `LAMBDA` around the wrapper can be
    given any argument by the operator that the `LAMBDA` is an argument of
    (`Op(LAMBDA u:  I!D(u))` with `Op(F(_)) == F(x')`), so it must not occur
    in the body: the same error as for a parameter in the scope of `ENABLED`
    or `\cdot` themselves. *)
    method private check_wrapper_parameters cx e w =
        if (if w.E_wrapper.enabled then expand_enabled else expand_cdot) then
            ignore (E_rigid.exists_free_identifier cx e
                (fun cx n occurrence ->
                    match (get_val_from_id cx n).core with
                    | Fresh (name, _, Unknown, _)
                            when Deque.size cx - n < benign_from ->
                        refuse ~at:occurrence
                            "Declared operator `%s` has unknown level and \
                             occurs within `ENABLED` or `\\cdot` of a \
                             definition of an instantiated module, where it \
                             would have to be a constant for expanding these \
                             operators. It is the parameter of a `LAMBDA`; \
                             expanding the operator that the `LAMBDA` is an \
                             argument of is expected to avoid this error."
                            name.core
                    | _ -> false))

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
    parameter: nothing is known about what it is applied to. An operator
    that primes a parameter has level 2 at least, so its level is more than
    what is allowed wherever the operator that it is passed to is applied to
    it within `ENABLED` or `\cdot`. *)
    method private arguments_need_expansion cx n args =
        let positions = E_evaluation.arguments memo cx n (List.length args) in
        List.exists2
            (fun position arg ->
                let level = E_levels.level_of cx arg in
                let max_level = match position with
                    | E_evaluation.Free | Next -> 3
                    | Current -> 1
                    | Bound -> if instantiation then 0 else 1 in
                level > max_level || E_evaluation.binds_argument memo cx arg)
            positions args

    (* `body` is the body of the definition of `Ix n`, the operator of `e`. *)
    method private expand ((_, cx) as scx) e n body =
        let hyp = get_val_from_id cx n in
        let name = hyp_name hyp in
        if not autouse then begin
            let (opname, pragma) = match expand_enabled, expand_cdot with
                | true, false ->
                    ("the operator `ENABLED`",
                     "`ExpandENABLED` proof directive")
                | false, true ->
                    ("the operator `\\cdot`", "`ExpandCdot` proof directive")
                | _ ->
                    ("the operators `ENABLED` and `\\cdot`",
                     "the proof directives `ExpandENABLED` and `ExpandCdot`")
                in
            refuse ~at:e
                "Hidden definition of operator `%s` needs expansion for \
                 soundly expanding %s (using rigid quantification).\n\
                 The expansion of %s has been activated with the %s from the \
                 module `TLAPS`.\n\
                 The operator `%s` is defined at: \n\t%s\n\
                 and the operator `%s` occurs at: \n\t%s\n\
                 Using the proof directive `AutoUSE` from the module `TLAPS`, \
                 or `BY DEF %s` is expected to avoid this error.\n"
                name opname opname pragma
                name (format_locus hyp)
                name (format_locus e)
                name
        end;
        Util.eprintf ~at:e ~prefix:"[INFO]: "
            "Auto-expanding the definition of operator:  %s\n" name;
        let body = E_subst.app_expr (E_subst.shift n) body in
        let e = match e.core with
            | Apply (_, args) ->
                E_subst.mark_call body args
                    (noprops (E_subst.normalize body args))
            | _ -> E_subst.mark_call body [] (noprops body.core) in
        (* The definition has been expanded to its original body, where `WF`
        and `SF` have not been replaced yet, see `Expr.Action.lambdify`. *)
        let e =
            if instantiation && expand_enabled then
                E_tla_norm.expand_fairness ((), cx) e
            else
                e in
        let expanded = self#expr scx (E_levels.recompute_level cx e) in
        match query e E_subst.expanded_call with
        | Some parts -> E_subst.restrict_call parts expanded
        | None -> expanded

    (* The arguments of an operator that is not expanded are visited: they can
    contain `ENABLED` and `\cdot`, also outside the scope of such an operator,
    and identifiers that must not occur in such a scope. *)
    method private arguments scx e =
        match e.core with
        | Apply (op, args) ->
            Apply (op, List.map (self#expr scx) args) @@ e
        | _ -> e

    (* An identifier or an application of level less than the bound, in the
    scope of `ENABLED` or `\cdot`. Its arguments are visited with the same
    bound: an argument that the operator ignores can have any level, and an
    argument can hide a parameter of unknown level (the level of `S(p)` is
    computed as if the parameter `p` were a constant). A `LAMBDA` within an
    argument is used by the operator at a level less than the bound, so its
    own parameters are not a concern. *)
    method private unexpanded ((_, cx) as scx) e =
        self#with_benign_from (min benign_from (Deque.size cx))
            (fun () -> self#arguments scx e)

    (* The identifier `Ix n`, or the operator `Ix n` applied to `args`. *)
    method private identifier ((scope, cx) as scx) e n args =
        let hyp = get_val_from_id cx n in
        let body = match hyp.core with
            | Defn ({core=Operator (_, body) | Bpragma (_, body, _)},
                    _, _, _) -> Some body
            | _ -> None in
        match body, scope with
        | Some body, _
                when args <> [] && (instantiation || scope <> None)
                    && self#arguments_need_expansion cx n args ->
            self#expand scx e n body
        | _, None ->
            self#arguments scx e
        | _, Some bound ->
            let level = E_levels.level_of cx e in
            let refuse_declared name shape reason =
                refuse ~at:e
                    "The declared operator `%s` occurs within the scope of \
                     `ENABLED` or `\\cdot` where soundness requires expanding \
                     expressions of level >= %d. %s \
                     A declared operator cannot be expanded.\n\
                     The operator `%s` is declared at:\n%s\n\
                     and has arity: %d"
                    name.core bound reason
                    name.core (format_locus hyp) (shape_to_arity shape) in
            match hyp.core with
            (* A parameter of a definition or of a `LAMBDA`.

            In a module that is being instantiated, it remains in the wrapper
            where it is written, with its prime if it has one, so that the
            wrapper has the meaning of the operator for every argument.

            In a proof obligation it is a parameter of a `LAMBDA`. The
            replacement by quantifiers is not correct for all arguments of the
            `LAMBDA`, unless the `LAMBDA` is itself within an argument of an
            operator of level less than the bound. *)
            | Fresh (name, shape, Unknown, _) ->
                if instantiation || Deque.size cx - n >= benign_from then
                    self#arguments scx e
                else
                    refuse_declared name shape
                        "It has unknown level: it is a parameter that can \
                         stand for an expression of any level."
            | _ when level < bound ->
                self#unexpanded scx e
            | Flex _ -> e
            | Fresh (name, shape, _, _) ->
                refuse_declared name shape (Printf.sprintf
                    "The expression has level %d." level)
            | Defn _ ->
                begin match body with
                | Some body -> self#expand scx e n body
                | None -> refuse ~at:e "This operator cannot be expanded."
                end
            | FreshTuply _ | Fact _ ->
                refuse ~at:e "This is not an identifier."

    method expr ((scope, cx) as scx) e =
        match E_wrapper.of_expr e with
        | Some w -> self#wrapper scx e w
        | None ->
        match e.core with
        | Apply ({core=Internal ENABLED} as op, [a]) when expand_enabled ->
            Apply (op, [self#argument (enter scope) cx a]) @@ e
        | Apply ({core=Internal Cdot} as op, [a; b]) when expand_cdot ->
            let a = self#argument (enter scope) cx a in
            let b = self#argument (Some 1) cx b in
            Apply (op, [a; b]) @@ e
        | Apply ({core=Internal ENABLED}, _) when scope <> None ->
            refuse_nested ~at:e "ENABLED" "\\cdot" "ExpandENABLED"
        | Apply ({core=Internal Cdot}, _) when scope <> None ->
            refuse_nested ~at:e "\\cdot" "ENABLED" "ExpandCdot"
        | Apply ({core=Internal (Prime | StrongPrime | UNCHANGED)} as op,
                [a]) ->
            Apply (op, [self#expr (prime scope, cx) a]) @@ e
        | Sub (op, a, v) ->
            let a = self#expr scx a in
            Sub (op, a, self#expr (prime scope, cx) v) @@ e
        | Ix n -> self#identifier scx e n []
        | Apply ({core=Ix n}, args) -> self#identifier scx e n args
        | _ -> super#expr scx e
end


let expand ?(instantiation=false) cx e
        ~expand_enabled ~expand_cdot ~autouse =
    assert (expand_enabled || expand_cdot);
    (new expansion ~expand_enabled ~expand_cdot ~autouse ~instantiation)#expr
        (None, cx) e
