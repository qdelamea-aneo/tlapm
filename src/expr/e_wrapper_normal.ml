(* Normal forms of the wrappers of `ENABLED` and `\cdot`. See the interface. *)
open Property
open E_t


class settled_visitor =
    object (self: 'self)
    inherit E_evaluation.visitor (E_evaluation.new_memo ())

    val mutable settled: bool = true

    method is_settled (cx: ctx) (e: expr): bool =
        settled <- true;
        self#expr ((Free, Free), cx) e;
        settled

    method action_operator _ _ =
        settled <- false

    method leaf (u, _) cx n e =
        if u <> E_evaluation.Free then begin
        let max_level = match u with
            | Bound -> 0
            | Current | Next | Free -> 1 in
        let level = match (get_val_from_id cx n).core with
            | Flex _ -> 1
            | Fresh (_, _, kind, _) ->
                begin match kind with
                (* A parameter of the definition remains in the wrapper where
                it is written, see `Expr.Wrapper`. *)
                | Constant | Unknown -> 0
                | State -> 1
                | Action -> 2
                | Temporal -> 3
                end
            | Defn _ -> E_levels.level_of cx e
            | FreshTuply _ | Fact _ ->
                failwith "Expr.Wrapper_normal.is_settled" in
        if level > max_level then
            settled <- false
        end
end


let is_settled (cx: ctx) (e: expr): bool =
    let visitor = new settled_visitor in
    visitor#is_settled cx e


let drop_rigid_primes (cx: ctx) (e: expr): expr =
    (* Replace `a'` by `a` in the body `e` of a wrapper, for each constant
    expression `a`. *)
    let visitor =
        object (self: 'self)
        inherit [unit] E_visit.map as super

        method expr (((), cx) as scx) e =
            match E_wrapper.of_expr e, e.core with
            | Some w, _ when w.shifted -> e  (* has been normalized *)
            | _, Apply ({core=Internal (Prime | StrongPrime)}, [a])
                    when E_rigid.is_rigid Obligation cx a -> a
            | _ -> super#expr scx e
    end in
    visitor#expr ((), cx) e


let is_clean (cx: ctx) (w: E_wrapper.t): bool =
    (* `cx` is the context of the body of `w`, which has level information. *)
    if w.enabled then
        E_levels.level_of cx w.body <= 1
    else match E_wrapper.cdot_parts w.body with
        | Some (b1, b2) ->
            E_levels.level_of cx b1 <= 1 && E_rigid.is_next_state cx b2
        | None -> false


(* The state is whether the expression is in the body of a definition of the
context (which is hidden, the others have been expanded): the meaning of a
wrapper there depends on the arguments of the operator, so it is left as it
is. *)
class normalizer =
    object (self: 'self)
    inherit [bool] E_visit.map as super

    method expr ((in_definition, cx) as scx) e =
        match E_wrapper.of_expr e with
        | Some w when w.shifted ->
            let cx = E_wrapper.context cx w in
            let body = self#expr (in_definition, cx) w.body
                |> E_levels.recompute_level cx
                |> drop_rigid_primes cx
                |> E_levels.recompute_level cx in
            let w = {w with body} in
            let e = E_wrapper.with_body e body in
            if in_definition || is_clean cx w then
                e
            else
                E_wrapper.to_operator w e
        | _ -> super#expr scx e

    method hyp ((_, cx) as scx) h =
        match h.core with
        | Defn (df, wd, vis, ex) ->
            let df = self#defn (true, cx) df in
            let h = Defn (df, wd, vis, ex) @@ h in
            (self#adj scx h, h)
        | _ -> super#hyp scx h
end


exception Found

let has_wrapper (cx: ctx) (e: expr): bool =
    let visitor =
        object
        inherit [unit] E_visit.iter as super

        method expr scx e =
            if E_wrapper.is_wrapper e then raise Found;
            super#expr scx e
    end in
    match visitor#expr ((), cx) e with
    | () -> false
    | exception Found -> true


let normalize (cx: ctx) (e: expr): expr =
    if has_wrapper cx e then
        E_levels.rm_expr_level cx ((new normalizer)#expr (false, cx) e)
    else
        e
