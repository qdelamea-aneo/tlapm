(* Expressions that have the same value in all states. See the interface. *)
open Property
open E_t


type use =
  | Obligation
  | Before_instance of int


(* Visits the free identifiers and the symbols of an expression. *)
let exists_free
        ~(primed: bool)
        ~(identifier: ctx -> int -> expr -> bool)
        ~(symbol: string -> bool)
        (cx: ctx)
        (e: expr):
            bool =
    let root = Deque.size cx in
    let found = ref false in
    let visitor = object (self: 'self)
        inherit [unit] E_visit.iter as super

        method expr (((), cx) as scx) e =
            if not !found then
            match E_wrapper.of_expr e with
            | Some w -> self#expr ((), E_wrapper.context cx w) w.body
            | None ->
            match e.core with
            | Ix n ->
                if Deque.size cx - n < root && identifier cx n e then
                    found := true
            | Opaque s ->
                if symbol s then found := true
            | Apply ({core=Internal (Prime | StrongPrime)}, _)
                    when not primed -> ()
            | _ -> super#expr scx e
    end in
    visitor#expr ((), cx) e;
    !found


let exists_free_identifier ?(primed=true) cx e test =
    exists_free ~primed ~identifier:test ~symbol:(fun _ -> false) cx e


let is_parameter (h: hyp): bool =
    match h.core with
    | Fresh (_, _, Unknown, _) -> true
    | Fresh (_, _, (Constant | State | Action | Temporal), _)
    | FreshTuply _ | Flex _ | Defn _ | Fact _ -> false


let has_free_parameter cx e =
    exists_free_identifier cx e
        (fun cx n _ -> is_parameter (get_val_from_id cx n))


let is_rigid_identifier use cx n =
    match use, (get_val_from_id cx n).core with
    | Obligation, Fresh (_, _, Constant, _) -> true
    | Before_instance base, Fresh (_, _, Constant, _) ->
        Deque.size cx - n >= base
    | Obligation,
      Defn ({core=Operator (_, e) | Bpragma (_, e, _)}, _, _, _) ->
        let cx = cx_front cx n in
        E_levels.level_of cx e = 0
        (* a definition in the scope of a parameter is that of a `LET` *)
        && (Deque.find cx is_parameter = None || not (has_free_parameter cx e))
    | Before_instance _, Defn _
    | Obligation, Defn ({core=Recursive _ | Instance _}, _, _, _)
    | _, (Fresh (_, _, (State | Action | Temporal | Unknown), _)
         | FreshTuply _ | Flex _ | Fact _) -> false


let is_rigid ?(symbols=false) use cx e =
    not (exists_free cx e
        ~primed:true
        ~identifier:(fun cx n _ -> not (is_rigid_identifier use cx n))
        ~symbol:(fun _ -> not symbols))


let is_state_level cx e =
    E_levels.level_of cx e <= 1 && not (has_free_parameter cx e)


let is_next_state cx e =
    is_rigid Obligation cx e
    || E_levels.level_of cx e <= 2
    && not (exists_free cx e
        ~primed:false
        ~identifier:(fun cx n _ -> not (is_rigid_identifier Obligation cx n))
        ~symbol:(fun _ -> true))
