(* Rewriting of `ENABLED` and `\cdot`. See the interface.

The rewriting replaces the occurrences of variables that `ENABLED` and `\cdot`
bind by the parameters of a wrapper (`E_wrapper`), after the definitions that
contain such occurrences have been expanded (`E_expand_defs`). For a proof
obligation, the wrappers are then replaced by quantifiers.

Lamport describes these two steps in Specifying Systems, Section 17.8 (pages
334--337). The first one has to come before the substitution of `INSTANCE`.
(The operator `-+->` would need a similar rewriting there. `Module.Elab`
refuses it instead.)

To replace the variables in one pass, the class `bind` first uses symbols
that are not bound to anything, and leaves the indices as they are:

    ENABLED (x' = y)   becomes   $EnabledWrapper(LAMBDA _, x#1:  x#1 = y)

`shift_params` then removes the parameter `_` and adjusts the indices to the
other parameters, `Expr.Anon` replaces the symbols by indices, and
`rename_params` gives the parameters names that are identifiers. *)
open Ext
open Property

open E_t


let expand_propositional_action_operators e =
    let apply b args = Apply (Internal b @@ e, args) @@ e in
    match e.core with
    | Apply ({core=Internal Builtin.UNCHANGED}, [v]) ->
        E_tla_norm.rewrite_unch v
    | Sub (Box, a, v) ->
        apply Builtin.Disj [a; E_tla_norm.rewrite_unch v]
    | Sub (Dia, a, v) ->
        apply Builtin.Conj [a; apply Builtin.Neg [E_tla_norm.rewrite_unch v]]
    | _ ->
        invalid_arg "Expr.Action.expand_propositional_action_operators"


(****************************************************************************)
(* Binding                                                                  *)
(****************************************************************************)

(* The variables bound by an occurrence of `ENABLED` or `\cdot`. *)
type binder = {
    (* The number of these operators around the occurrence. It makes the
    symbols of nested occurrences different. *)
    depth : int ;
    (* From symbols to the positions in the context of the variables that
    they stand for. *)
    symbols : (string, int) Hashtbl.t ;
}

let symbol (binder: binder) (name: string) (pos: int): string =
    (* The symbol for the variable declared at `pos`. Different variables can
    have the same name, for example a variable bound by `\EE` in an expanded
    definition, and a variable in an argument of the defined operator. *)
    let s = name ^ "#" ^ string_of_int binder.depth in
    let s = match Hashtbl.find_opt binder.symbols s with
        | Some other when other <> pos -> s ^ "#" ^ string_of_int pos
        | _ -> s in
    Hashtbl.replace binder.symbols s pos;
    s


let make_unshifted ~enabled (names: string list) (body: expr): expr =
    (* If no variable is bound, there is a parameter that does not occur in
    the body, so that the wrapper is a `LAMBDA` in all cases. *)
    let names = if names = [] then ["r#0"] else names in
    let params = List.map (fun name -> (noprops name, Shape_expr))
        (E_wrapper.unshifted :: names) in
    E_wrapper.make ~enabled params body


(* The state is the pair of the operators that bind, at this place, the
variables that are not under a prime, and those that are, if any. *)
class bind ~lambdify_enabled ~lambdify_cdot (use: E_rigid.use) =
    object (self: 'self)
    inherit [binder option * binder option] E_visit.map_visible_hyp as super

    method expr (((unprimed, primed), cx) as scx) e =
        let in_scope = unprimed <> None || primed <> None in
        let binder =
            let depth = function
                | None -> 0
                | Some binder -> binder.depth in
            { depth = 1 + max (depth unprimed) (depth primed) ;
              symbols = Hashtbl.create 16 } in
        let wrap ~enabled body =
            let names = E_visit.set_to_list binder.symbols in
            (make_unshifted ~enabled names body).core @@ e in
        match E_wrapper.of_expr e with
        | Some w when w.shifted ->
            (* From an earlier call. Each part of the body is evaluated where
            it is written (`E_expand_defs`), so the variables in it are bound
            by the operators around the wrapper. *)
            let cx = E_wrapper.context cx w in
            E_wrapper.with_body e (self#expr ((unprimed, primed), cx) w.body)
        | Some _ -> e
        | None ->
        match e.core with
        | Apply ({core=Internal ENABLED}, [a]) when lambdify_enabled ->
            wrap ~enabled:true
                (self#expr ((unprimed, Some binder), cx) a)
        | Apply ({core=Internal Cdot}, [a; b]) when lambdify_cdot ->
            let a = self#expr ((unprimed, Some binder), cx) a in
            let b = self#expr ((Some binder, primed), cx) b in
            (* The two arguments are kept apart: what is not replaced by a
            parameter is evaluated in different states in them. *)
            wrap ~enabled:false (noprops (Tuple [a; b]))
        | Apply ({core=Internal (ENABLED | Cdot)}, _) when in_scope ->
            (* refused by `E_expand_defs` *)
            Errors.bug ~at:e
                "Expr.Action: an operator in the scope of ENABLED or \\cdot"
        | Apply ({core=Internal (Prime | StrongPrime)} as op, [a]) ->
            let a = self#expr ((primed, None), cx) a in
            (* The variables of `a` that the operator binds have been replaced
            by symbols for constants. If nothing else in `a` can vary, now or
            after the substitution of `INSTANCE`, then the prime is omitted.
            Otherwise it stays with the rest of `a`, see `E_wrapper`. *)
            if primed <> None && E_rigid.is_rigid ~symbols:true use cx a then
                a
            else
                Apply (op, [a]) @@ e
        | Ix n ->
            begin match unprimed, (get_val_from_id cx n).core with
            | Some binder, Flex name ->
                let pos = Deque.size cx - n in
                Opaque (symbol binder name.core pos) @@ e
            | _ -> e
            end
        | Apply ({core=Internal UNCHANGED}, _)
        | Sub _ when in_scope ->
            self#expr scx (expand_propositional_action_operators e)
        | Apply ({core=Opaque name}, _) ->
            Errors.bug ~at:e
                ("Expr.Action: the operator `" ^ name ^ "` is not declared")
        | _ -> super#expr scx e
end


class shift_params =
    object (self: 'self)
    inherit E_subst.map_visible_hyp as super

    method expr (s: E_subst.sub) (e: expr): expr =
        match E_wrapper.of_expr e with
        | Some {shifted=false; params=(_ :: params); enabled; body} ->
            (* First `s`, which accounts for what is around this `LAMBDA`, then
            the shift for its parameters. In the other order, an identifier
            that is bound between two such `LAMBDA`s (by a quantifier between
            two nested `ENABLED`, for example) would be shifted as if it were
            declared outside the outer one: `s` leaves the index of that
            identifier unchanged, but not the same index plus `n`. *)
            let n = List.length params in
            let s = E_subst.compose (E_subst.shift n) s in
            E_wrapper.make ~enabled params (self#expr s body)
        | _ -> super#expr s e
end


class rename_params (used_identifiers: string list) =
    object (self: 'self)
    inherit [unit] E_visit.map_visible_hyp as super

    method private signature params =
        let taken: (string, unit) Hashtbl.t = Hashtbl.create 16 in
        let rename p =
            let (name, depth) = match String.split_on_char '#' p with
                | name :: depth :: _ -> (name, int_of_string depth)
                | _ -> assert false in
            let rec fresh i =
                let id = name ^ "_" ^ string_of_int i in
                if List.mem id used_identifiers || Hashtbl.mem taken id then
                    fresh (i + 1)
                else
                    id in
            let id = fresh depth in
            Hashtbl.replace taken id ();
            id in
        List.map (fun (p, shp) -> (noprops (rename p.core), shp)) params

    method expr (((), cx) as scx) e =
        let is_symbol (p, _) = String.contains p.core '#' in
        match E_wrapper.of_expr e with
        | Some w when List.exists is_symbol w.params ->
            let body = self#expr ((), E_wrapper.context cx w) w.body in
            E_wrapper.make ~enabled:w.enabled (self#signature w.params) body
        | _ -> super#expr scx e
end


let bind ~instantiation cx e
        ~lambdify_enabled ~lambdify_cdot ~autouse ~used_identifiers =
    let e = E_expand_defs.expand ~instantiation cx
        (E_levels.recompute_level cx e)
        ~expand_enabled:lambdify_enabled
        ~expand_cdot:lambdify_cdot
        ~autouse in
    let use =
        if instantiation then E_rigid.Before_instance (Deque.size cx)
        else E_rigid.Obligation in
    let e = (new bind ~lambdify_enabled ~lambdify_cdot use)#expr
        ((None, None), cx) e in
    let e = (new shift_params)#expr (E_subst.shift 0) e in
    let e = E_anon.anon_again#expr ([], cx) e in
    (new rename_params used_identifiers)#expr ((), cx) e


let lambdify ?(instantiation=false) cx e
        ~lambdify_enabled ~lambdify_cdot ~autouse ~used_identifiers =
    (* Instantiation does not distribute over `ENABLED`, and hence not over
    `WF` and `SF`, which contain it. *)
    let e =
        if lambdify_enabled then
            E_tla_norm.expand_fairness ((), cx) e
        else
            e in
    bind ~instantiation cx e
        ~lambdify_enabled ~lambdify_cdot ~autouse ~used_identifiers


(****************************************************************************)
(* Quantifiers                                                              *)
(****************************************************************************)

class quantify ~expand_enabled ~expand_cdot =
    object (self: 'self)
    inherit [unit] E_visit.map_visible_hyp as super

    method expr (((), cx) as scx) e =
        match E_wrapper.of_expr e with
        | Some w when (if w.enabled then expand_enabled else expand_cdot) ->
            let bounds = E_t.From_string.make_const_decls
                (List.map (fun (p, _) -> p.core) w.params) in
            (* The wrapper is clean (`E_expand_defs`), so the conjunction of
            the two arguments of `\cdot` is its meaning. *)
            let body = match E_wrapper.cdot_parts w.body with
                | Some (a, b) when not w.enabled ->
                    noprops (List (And, [a; b]))
                | _ -> w.body in
            let body = self#expr ((), E_wrapper.context cx w) body in
            noprops (Quant (Exists, bounds, body))
        | _ -> super#expr scx e
end


(* `\E v:  A \/ B` is written `(\E v:  A) \/ (\E v:  B)`. *)
class distribute_exists =
    object (self: 'self)
    inherit [unit] E_visit.map_visible_hyp as super

    method expr scx e =
        let exists bounds a = Quant (Exists, bounds, a) @@ e in
        match e.core with
        | Quant (Exists, bounds, ({core=List (Or, es)} as body)) ->
            self#expr scx (List (Or, List.map (exists bounds) es) @@ body)
        | Quant (Exists, bounds,
                ({core=Apply ({core=Internal Disj} as op, es)} as body)) ->
            self#expr scx (Apply (op, List.map (exists bounds) es) @@ body)
        | _ -> super#expr scx e
end


let expand_action_operators cx e
        ~expand_enabled ~expand_cdot ~autouse ~used_identifiers =
    assert (expand_enabled || expand_cdot);
    let e = bind ~instantiation:false cx e
        ~lambdify_enabled:expand_enabled
        ~lambdify_cdot:expand_cdot
        ~autouse ~used_identifiers in
    let e = (new quantify ~expand_enabled ~expand_cdot)#expr ((), cx) e in
    (new distribute_exists)#expr ((), cx) e
