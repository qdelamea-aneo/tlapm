(* Leibniz operators. See the interface. *)
open Ext
open Property

open E_t


type leibniz_args = bool array

let leibniz_prop: leibniz_args pfuncs =
    Property.make "Expr.Substitutive.leibniz_args"

let leibniz_args (df: defn): leibniz_args =
    match Property.query df leibniz_prop with
    | Some args -> args
    | None -> invalid_arg "Expr.Substitutive.leibniz_args"


(* The declarations made for the operators of the `LET`s entered so far, with
the arguments in which the operators are Leibniz. A declaration is made
each time a `LET` is entered, so it has one context, and it identifies the
operator (by physical equality). *)
type lets = (hyp * leibniz_args Lazy.t) list ref


(* Whether an expression is a function of the value of the declaration at
position `target` of the context, counted from the front. The state of the
visitor is whether the expression at hand is evaluated in the current state:
the declaration must not occur where it is not. *)
class leibniz_visitor (lets: lets) (target: int) = object (self: 'self)
    inherit [bool] E_visit.iter as super

    val mutable leibniz = true
    (* operators of `lets` whose bodies have been visited, with the state *)
    val mutable visited: (hyp * bool) list = []

    method result = leibniz

    (* An occurrence of the identifier `Ix n`. An identifier that is
    defined in the scope of the target stands for its body. *)
    method private occurrence (current, cx) n =
        let pos = Deque.size cx - n in
        if pos = target then begin
            if not current then leibniz <- false
        end else if pos > target then
            let h = get_val_from_id cx n in
            match h.core with
            | Defn ({core=Operator (_, e) | Bpragma (_, e, _)}, _, _, _) ->
                let done_ = List.exists
                    (fun (g, state) -> g == h && state = current) visited in
                if not done_ then begin
                    if Stdlib.List.mem_assq h !lets then
                        visited <- (h, current) :: visited;
                    self#expr (current, cx_front cx n) e
                end
            | Defn ({core=Recursive _ | Instance _}, _, _, _) ->
                leibniz <- false
            | Fresh _ | FreshTuply _ | Flex _ | Fact _ -> ()

    method private arguments (current, cx) leibniz_args args =
        (* If the numbers differ, nothing is known. *)
        let known = Array.length leibniz_args = List.length args in
        List.iteri (fun i arg ->
            let current = current && known && leibniz_args.(i) in
            self#expr (current, cx) arg) args

    method private operator_args cx n n_args =
        let h = get_val_from_id cx n in
        match h.core with
        | Fresh (_, _, Constant, _) -> Array.make n_args true
        | Defn ({core=Operator (_, e) | Bpragma (_, e, _)} as df, _, _, _) ->
            if Property.has df leibniz_prop then
                leibniz_args df
            else begin match Stdlib.List.assq_opt h !lets with
                | Some args -> Lazy.force args
                | None -> self#lambda_args (cx_front cx n) e
            end
        | Fresh (_, _, (State | Action | Temporal | Unknown), _)
        | Defn ({core=Recursive _ | Instance _}, _, _, _)
        | FreshTuply _ | Flex _ | Fact _ -> [| |]

    method lambda_args cx e =
        match e.core with
        | Lambda (params, body) ->
            let base = Deque.size cx in
            let cx = Deque.append_list cx (List.map
                (fun (v, shp) -> Fresh (v, shp, Unknown, Unbounded) @@ v)
                params) in
            Array.init (List.length params) (fun i ->
                let visitor = new leibniz_visitor lets (base + i) in
                visitor#expr (true, cx) body;
                visitor#result)
        | _ -> [| |]

    method expr ((_, cx) as scx) e =
        let elsewhere = (false, cx) in
        match e.core with
        | Ix n ->
            self#occurrence scx n
        | Apply ({core=Internal b}, args) when Builtin.is_modal b ->
            List.iter (self#expr elsewhere) args
        | Apply (_, args) when E_wrapper.is_wrapper e ->
            List.iter (self#expr elsewhere) args
        | Sub (_, e1, e2)
        | Tsub (_, e1, e2)
        | Fair (_, e1, e2) ->
            self#expr elsewhere e1;
            self#expr elsewhere e2
        | Apply ({core=Ix n}, args) ->
            self#occurrence scx n;
            let leibniz_args = self#operator_args cx n (List.length args) in
            self#arguments scx leibniz_args args
        | Apply ({core=Lambda _} as op, args) ->
            self#expr scx op;
            self#arguments scx (self#lambda_args cx op) args
        | Let (ds, e) ->
            (* The bodies are visited where the operators are used. *)
            let declare cx df =
                let h = Defn (df, User, Visible, Local) @@ df in
                let args = match df.core with
                    | Operator (_, e) -> lazy (self#lambda_args cx e)
                    | _ -> lazy [| |] in
                lets := (h, args) :: !lets;
                Deque.snoc cx h in
            let cx = List.fold_left declare cx ds in
            self#expr (fst scx, cx) e
        (* `\EE` and `\AA` range over behaviors with added stuttering steps,
        so an action-level argument denotes something else in their scope
        than outside. State-level arguments keep their value (the first
        state is the same), but this information does not depend on the
        level of the argument. *)
        | Tquant _
        (* A theorem with assumptions, in a parametrized instance of its
        module, is a definition with a sequent as body. A sequent is not an
        operator of its parameters. *)
        | Sequent _ ->
            super#expr elsewhere e
        | _ -> super#expr scx e

    method instance _ _ =
        assert false  (* `INSTANCE` statements have been expanded *)
end


let lambda_args (cx: ctx) (e: expr): leibniz_args =
    (new leibniz_visitor (ref []) max_int)#lambda_args cx e


let rec is_leibniz (cx: ctx) (e: expr): bool =
    match e.core with
    | Lambda _ -> Array.for_all Fun.id (lambda_args cx e)
    | Internal b -> not (Builtin.is_modal b)
    | Ix n ->
        begin match (get_val_from_id cx n).core with
        | Defn ({core=Operator (_, e) | Bpragma (_, e, _)}, _, _, _) ->
            is_leibniz (cx_front cx n) e
        | Fresh (_, _, Constant, _)
        | Fresh (_, Shape_expr, _, _)
        | Flex _ -> true
        | Fresh (_, Shape_op _, (State | Action | Temporal | Unknown), _)
        | Defn ({core=Recursive _ | Instance _}, _, _, _)
        | FreshTuply _ | Fact _ -> false
        end
    (* The name of an operator, before indices are computed; or a symbol for
    a coalesced expression, which the caller has to know. *)
    | Opaque _ | Bang _ -> false
    (* not operators *)
    | Sequent _ | Apply _ | If _ | List _ | Let _ | Quant _ | QuantTuply _
    | Tquant _ | Choose _ | ChooseTuply _ | SetSt _ | SetStTuply _ | SetOf _
    | SetOfTuply _ | SetEnum _ | Product _ | Tuple _ | Fcn _ | FcnTuply _
    | FcnApp _ | Arrow _ | Rect _ | Record _ | Except _ | Dot _ | Sub _
    | Tsub _ | Fair _ | Case _ | String _ | Num _ | At _ -> true
    | With (e, _) | Parens (e, _) -> is_leibniz cx e


let is_leibniz_arg (cx: ctx) (n: int) (i: int): bool =
    match (get_val_from_id cx n).core with
    | Defn ({core=Operator (_, e) | Bpragma (_, e, _)} as df, _, _, _) ->
        let args = match Property.query df leibniz_prop with
            | Some args -> args
            | None -> lambda_args (cx_front cx n) e in  (* of a `LET` *)
        i < Array.length args && args.(i)
    | Fresh (_, _, Constant, _) -> true
    | Fresh (_, _, (State | Action | Temporal | Unknown), _)
    | Defn ({core=Recursive _ | Instance _}, _, _, _)
    | FreshTuply _ | Flex _ | Fact _ -> false


let contains_sequent cx e =
    let visitor = object
        inherit [unit] E_visit.iter as super
        method expr scx e =
            match e.core with
            | Sequent _ -> raise Exit
            | _ -> super#expr scx e
    end in
    try visitor#expr ((), cx) e; false with Exit -> true


class set_leibniz_args = object (self: 'self)
    inherit [unit] E_visit.map_visible_hyp as super

    (* An expression without a sequent has no context to annotate. It is
    returned as it is, not copied: what is recorded about its nodes (see
    `E_levels`) stays valid. *)
    method expr scx e =
        if contains_sequent (snd scx) e then super#expr scx e else e

    method hyp ((_, cx) as scx) h =
        (* A property that is already there is not used: the body can have
        changed since. *)
        let set df core e =
            let e = self#expr scx e in
            assign (core e @@ df) leibniz_prop (lambda_args cx e) in
        match h.core with
        | Defn ({core=Operator (name, e)} as df, wd, vis, ex) ->
            let df = set df (fun e -> Operator (name, e)) e in
            let h = Defn (df, wd, vis, ex) @@ h in
            (E_visit.adj scx h, h)
        | Defn ({core=Bpragma (name, e, l)} as df, wd, vis, ex) ->
            let df = set df (fun e -> Bpragma (name, e, l)) e in
            let h = Defn (df, wd, vis, ex) @@ h in
            (E_visit.adj scx h, h)
        | _ -> super#hyp scx h
end


let compute_subst (cx: ctx) (e: expr): expr =
    (new set_leibniz_args)#expr ((), cx) e
