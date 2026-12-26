(* Where the parts of an expression are evaluated. See the interface. *)
open Property
open E_t


(* The order of the constructors matters. *)
type position = Bound | Current | Free

let min (a: position) (b: position): position = Stdlib.min a b


(* `operator_arguments` is the function `arguments` below. *)
class virtual visitor_with
        (operator_arguments: ctx -> int -> int -> position list) =
    object (self: 'self)
    inherit [position * position] E_visit.iter as super

    method virtual leaf: position * position -> ctx -> int -> expr -> unit

    method action_operator (_: ctx) (_: expr) = ()

    method expr (((u, p), cx) as scx) e =
        let inner = (min u Current, Bound) in
        match E_wrapper.of_expr e with
        | Some w ->
            let cx = E_wrapper.context cx w in
            if w.enabled then
                self#expr (inner, cx) w.body
            else begin match E_wrapper.cdot_parts w.body with
                | Some (b1, b2) ->
                    self#expr (inner, cx) b1;
                    self#expr ((Bound, p), cx) b2
                | None ->
                    self#expr ((Bound, Bound), cx) w.body
            end
        | None ->
        match e.core with
        | Apply ({core=Internal (Prime | StrongPrime)}, [a]) ->
            self#expr ((p, Bound), cx) a
        | Apply ({core=Internal UNCHANGED}, [a]) ->
            self#action_operator cx e;
            self#expr ((min u p, Bound), cx) a
        | Apply ({core=Internal ENABLED}, [a]) ->
            self#action_operator cx e;
            self#expr (inner, cx) a
        | Apply ({core=Internal Cdot}, [a; b]) ->
            self#action_operator cx e;
            self#expr (inner, cx) a;
            self#expr ((Bound, p), cx) b
        | Sub (_, a, v)
        | Tsub (_, a, v) ->
            self#action_operator cx e;
            self#expr scx a;
            self#expr ((min u p, Bound), cx) v
        | Fair (_, v, a) ->  (* contains `ENABLED <<a>>_v` *)
            self#action_operator cx e;
            self#expr (inner, cx) a;
            self#expr ((Bound, Bound), cx) v
        | Ix n ->
            self#leaf (u, p) cx n e
        | Apply ({core=Ix n}, args) ->
            self#leaf (u, p) cx n e;
            (* An operator can itself put an argument in the scope of
            `ENABLED` or `\cdot`. *)
            List.iter2
                (fun position arg ->
                    let scx = match position with
                        | Free -> scx
                        | Current -> (inner, cx)
                        | Bound -> ((Bound, Bound), cx) in
                    self#expr scx arg)
                (operator_arguments cx n (List.length args)) args
        | _ -> super#expr scx e
end


type memo = position list E_context_memo.t


(* The least position of the occurrences of the declaration at `target`
(counted from the front of the context). *)
class least_position operator_arguments (target: int) =
    object (self: 'self)
    inherit visitor_with operator_arguments

    val mutable result: position = Free
    val visited: unit E_context_memo.t array array =
        Array.init 3 (fun _ -> Array.init 3 (fun _ -> E_context_memo.create ()))

    method result = result

    method leaf (u, p) cx n _ =
        let pos = Deque.size cx - n in
        if pos = target then
            result <- min result u
        else if pos > target then
            match (get_val_from_id cx n).core with
            | Defn ({core=Operator (_, body) | Bpragma (_, body, _)},
                    _, _, _) ->
                (* A definition of a `LET` in the scope of the declaration.
                What it mentions is evaluated where it is used. *)
                let index = function Bound -> 0 | Current -> 1 | Free -> 2 in
                E_context_memo.find visited.(index u).(index p) cx n (fun () ->
                    self#expr ((u, p), cx_front cx n) body)
            | Defn ({core=Recursive _ | Instance _}, _, _, _) ->
                result <- Bound
            | Fresh _ | FreshTuply _ | Flex _ | Fact _ -> ()
end


let rec lambda_arguments (memo: memo) cx params body: position list =
    let base = Deque.size cx in
    let cx = Deque.append_list cx (List.map
        (fun (v, shp) -> Fresh (v, shp, Unknown, Unbounded) @@ v)
        params) in
    List.mapi
        (fun i _ ->
            let visitor =
                new least_position (arguments_memo memo) (base + i) in
            visitor#expr ((Free, Free), cx) body;
            visitor#result)
        params

and arguments_memo memo cx n n_args =
    let all position = List.init n_args (fun _ -> position) in
    match (get_val_from_id cx n).core with
    (* a function of the values of its arguments *)
    | Fresh (_, _, Constant, _) -> all Free
    (* a parameter that is an operator: see `binds_argument` *)
    | Fresh (_, _, Unknown, _) -> all Free
    | Defn ({core=Operator (_, {core=Lambda (params, body)})
            | Bpragma (_, {core=Lambda (params, body)}, _)}, _, _, _)
            when List.length params = n_args ->
        E_context_memo.find memo cx n (fun () ->
            lambda_arguments memo (cx_front cx n) params body)
    | Fresh (_, _, (State | Action | Temporal), _)
    | FreshTuply _ | Flex _ | Defn _ | Fact _ -> all Bound


let new_memo () = E_context_memo.create ()
let arguments = arguments_memo


class virtual visitor memo = visitor_with (arguments_memo memo)


let binds_argument (memo: memo) (cx: ctx) (e: expr): bool =
    let any = List.exists (fun position -> position <> Free) in
    match e.core with
    | Lambda (params, body) ->
        any (lambda_arguments memo cx params body)
    | Ix n ->
        begin match (get_val_from_id cx n).core with
        | Defn ({core=Operator (_, {core=Lambda (params, _)})
                | Bpragma (_, {core=Lambda (params, _)}, _)}, _, _, _) ->
            any (arguments memo cx n (List.length params))
        | Fresh (_, Shape_op _, (State | Action | Temporal), _) -> true
        | Fresh (_, Shape_op _, (Constant | Unknown), _)
        | Fresh (_, Shape_expr, _, _)
        | FreshTuply _ | Flex _ | Defn _ | Fact _ -> false
        end
    | Internal b -> Builtin.is_modal b
    | _ -> false
