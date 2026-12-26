(* Leibniz operators. See the interface. *)
open Ext
open Property

open E_t


(* {2 Conditions}

Inside this module a condition refers to an operator parameter by the
position of its declaration in the context, counted from the front. The
condition that is stored in a definition, and that the interface describes,
counts from the first parameter of the definition instead. *)

type condition =
    | Never
    | If of int list

let always = If []

let both (c: condition) (d: condition): condition =
    match c, d with
    | Never, _ | _, Never -> Never
    | If ps, If qs -> If (Stdlib.List.sort_uniq compare (ps @ qs))

let all: condition list -> condition = List.fold_left both always

(* The condition `c` where the declaration at the position `base + i` is
replaced by an operator that is Leibniz under the condition `actual i`. *)
let substitute (base: int) (actual: int -> condition) (c: condition) =
    match c with
    | Never -> Never
    | If ps ->
        let (own, free) = List.partition (fun p -> p >= base) ps in
        all (If free :: List.map (fun p -> actual (p - base)) own)

(* Nothing is known about what replaces the declarations from `base`. *)
let outside (base: int): condition -> condition =
    substitute base (fun _ -> Never)


type leibniz_args = condition array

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


let declare_params (cx: ctx) params: ctx =
    Deque.append_list cx (List.map
        (fun (v, shp) -> Fresh (v, shp, Unknown, Unbounded) @@ v) params)


(* Under which condition an expression is a function of the value of the
declaration at position `target` of the context, counted from the front. The
state of the visitor is the condition under which the value of the expression
at hand is needed in the current state only: the target must not occur where
this is `Never`.

For the argument of an operator parameter this holds if the parameter stands
for a Leibniz operator. *)
class leibniz_visitor (lets: lets) (target: int) = object (self: 'self)
    inherit [condition] E_visit.iter as super

    (* `None` as long as the target does not occur *)
    val mutable result: condition option = None
    (* the results for the bodies of the operators of `lets` *)
    val mutable visited: (hyp * condition option) list = []

    method result = Option.default always result

    method private occurs state =
        result <- Some (both state self#result)

    (* The result for the body of an operator that is defined in the
    context `cx`. It can refer to the parameters of the operator. *)
    method private body cx (e: expr): condition option =
        let outer = result in
        result <- None;
        begin match e.core with
        | Lambda (params, body) ->
            self#expr (always, declare_params cx params) body
        | _ -> self#expr (always, cx) e
        end;
        let inner = result in
        result <- outer;
        inner

    (* An occurrence of the operator `e` of the context `cx`, with the body
    of its definition, or with a `LAMBDA`. *)
    method private body_occurs state cx actual inner =
        Option.iter (fun c ->
            self#occurs (both state (substitute (Deque.size cx) actual c)))
            inner

    (* An occurrence of the identifier `Ix n`. An identifier that is
    defined in the scope of the target stands for its body. The operator
    parameters of the identifier are replaced by operators that are Leibniz
    under the conditions `actual`. *)
    method private occurrence (state, cx) actual n =
        let pos = Deque.size cx - n in
        if pos = target then
            self#occurs state
        else if pos > target then
            let h = get_val_from_id cx n in
            match h.core with
            | Defn ({core=Operator (_, e) | Bpragma (_, e, _)}, _, _, _) ->
                let cx = cx_front cx n in
                let inner = match Stdlib.List.assq_opt h visited with
                    | Some inner -> inner
                    | None ->
                        let inner = self#body cx e in
                        if Stdlib.List.mem_assq h !lets then
                            visited <- (h, inner) :: visited;
                        inner in
                self#body_occurs state cx actual inner
            | Defn ({core=Recursive _ | Instance _}, _, _, _) ->
                self#occurs Never
            | Fresh _ | FreshTuply _ | Flex _ | Fact _ -> ()

    (* The conditions for the arguments of the operator `op`, before those
    for the operators among the arguments are taken into account, and the
    position from which the conditions refer to the parameters of `op`. *)
    method private operator_args cx op n_args: int * leibniz_args =
        let size = Deque.size cx in
        match op.core with
        | Internal b ->
            (size, Array.make n_args
                (if Builtin.is_modal b then Never else always))
        | Lambda _ -> (size, self#lambda_args cx op)
        | With (op, _) | Parens (op, _) -> self#operator_args cx op n_args
        | Ix n ->
            let h = get_val_from_id cx n in
            let base = size - n in
            let args = match h.core with
                | Fresh (_, _, Constant, _) -> Array.make n_args always
                | Fresh (_, Shape_op _, Unknown, _) ->
                    (* The condition refers to this parameter itself, not to
                    a parameter of it. *)
                    Array.make n_args (If [base])
                | Defn ({core=Operator (_, e) | Bpragma (_, e, _)} as df,
                        _, _, _) ->
                    if Property.has df leibniz_prop then
                        Array.map (function
                            | Never -> Never
                            | If ps -> If (List.map ((+) base) ps))
                            (leibniz_args df)
                    else begin match Stdlib.List.assq_opt h !lets with
                        | Some args -> Lazy.force args
                        | None -> self#lambda_args (cx_front cx n) e
                    end
                | Fresh (_, Shape_expr, Unknown, _)
                | Fresh (_, _, (State | Action | Temporal), _)
                | Defn ({core=Recursive _ | Instance _}, _, _, _)
                | FreshTuply _ | Flex _ | Fact _ -> [| |] in
            let base = match h.core with
                | Defn _ -> base
                | Fresh _ | FreshTuply _ | Flex _ | Fact _ -> size in
            (base, args)
        (* a name before indices are computed, or a symbol *)
        | Opaque s ->
            (size, Array.make n_args
                (if E_wrapper.is_name s then Never else always))
        | _ -> (size, [| |])

    (* The conditions for the arguments `args` of `op`. *)
    method application_args cx op (args: expr list): condition list =
        let (base, conditions) = self#operator_args cx op (List.length args) in
        if Array.length conditions <> List.length args then
            (* nothing is known *)
            List.map (fun _ -> Never) args
        else
            Array.to_list
                (Array.map (substitute base (self#actual cx args)) conditions)

    (* The condition for the operator that is the `i`-th argument. *)
    method private actual cx (args: expr list) (i: int): condition =
        match Stdlib.List.nth_opt args i with
        | Some arg -> self#operator_condition ~expression:Never cx arg
        | None -> Never

    (* The condition under which `op` is an operator that is Leibniz in all
    its arguments, or `expression` if `op` is not an operator. *)
    method operator_condition ~(expression: condition) cx op: condition =
        let size = Deque.size cx in
        match op.core with
        | Internal b -> if Builtin.is_modal b then Never else always
        | Lambda _ ->
            outside size (all (Array.to_list (self#lambda_args cx op)))
        | Ix n ->
            begin match (get_val_from_id cx n).core with
            | Fresh (_, Shape_expr, _, _) | Flex _ -> expression
            | Fresh (_, Shape_op _, Constant, _) -> always
            | Fresh (_, Shape_op _, Unknown, _) -> If [size - n]
            | Fresh (_, Shape_op _, (State | Action | Temporal), _)
            | Defn ({core=Recursive _ | Instance _}, _, _, _)
            | FreshTuply _ | Fact _ -> Never
            | Defn ({core=Operator (_, ({core=Lambda (vs, _)}))
                        | Bpragma (_, ({core=Lambda (vs, _)}), _)}, _, _, _) ->
                let (base, args) =
                    self#operator_args cx op (List.length vs) in
                outside base (all (Array.to_list args))
            | Defn ({core=Operator (_, e) | Bpragma (_, e, _)}, _, _, _) ->
                self#operator_condition ~expression (cx_front cx n) e
            end
        (* The name of an operator, before indices are computed; or a symbol
        for a coalesced expression, which the caller has to know. *)
        | Opaque _ | Bang _ -> Never
        (* The prime of an operator, which is what remains of the prime of an
        application (see `Action`), is applied to the values of its arguments
        in the current state. *)
        | Apply ({core=Internal (Prime | StrongPrime)},
                 [{core=Ix _} as op]) ->
            self#operator_condition ~expression cx op
        | With (op, _) | Parens (op, _) ->
            self#operator_condition ~expression cx op
        (* not operators *)
        | Sequent _ | Apply _ | If _ | List _ | Let _ | Quant _ | QuantTuply _
        | Tquant _ | Choose _ | ChooseTuply _ | SetSt _ | SetStTuply _
        | SetOf _ | SetOfTuply _ | SetEnum _ | Product _ | Tuple _ | Fcn _
        | FcnTuply _ | FcnApp _ | Arrow _ | Rect _ | Record _ | Except _
        | Dot _ | Sub _ | Tsub _ | Fair _ | Case _ | String _ | Num _
        | At _ -> expression

    (* The conditions for the arguments of an operator that is defined in the
    context `cx`. They refer to its parameters. *)
    method lambda_args cx e: leibniz_args =
        match e.core with
        | Lambda (params, body) ->
            let base = Deque.size cx in
            let cx = declare_params cx params in
            Array.init (List.length params) (fun i ->
                let visitor = new leibniz_visitor lets (base + i) in
                visitor#expr (always, cx) body;
                visitor#result)
        | _ -> [| |]

    method expr ((state, cx) as scx) e =
        let elsewhere = (Never, cx) in
        let unknown _ = Never in
        match e.core with
        | Ix n ->
            self#occurrence scx unknown n
        | Lambda _ ->
            self#body_occurs state cx unknown (self#body cx e)
        | Apply (op, args) ->
            let actual = self#actual cx args in
            begin match op.core with
            | Ix n -> self#occurrence scx actual n
            | Lambda _ -> self#body_occurs state cx actual (self#body cx op)
            | _ -> self#expr scx op
            end;
            List.iter2 (fun condition arg ->
                self#expr (both state condition, cx) arg)
                (self#application_args cx op args) args
        | Sub (_, e1, e2)
        | Tsub (_, e1, e2)
        | Fair (_, e1, e2) ->
            self#expr elsewhere e1;
            self#expr elsewhere e2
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
            self#expr (state, cx) e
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


(* A visitor for what does not depend on a target. *)
let analysis () = new leibniz_visitor (ref []) max_int


(* The property of a definition: a parameter of an enclosing operator, on
which a definition in a sequent can depend, stands for any operator. *)
let definition_args (cx: ctx) (e: expr): leibniz_args =
    let base = Deque.size cx in
    Array.map (function
        | If ps when List.for_all (fun p -> p >= base) ps ->
            If (List.map (fun p -> p - base) ps)
        | If _ | Never -> Never)
        ((analysis ())#lambda_args cx e)


let is_leibniz (cx: ctx) (e: expr): bool =
    (analysis ())#operator_condition ~expression:always cx e = always


let are_leibniz_args (cx: ctx) (op: expr) (args: expr list): bool list =
    List.map ((=) always) ((analysis ())#application_args cx op args)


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
            assign (core e @@ df) leibniz_prop (definition_args cx e) in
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
