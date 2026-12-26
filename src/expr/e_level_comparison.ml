(* The pragma `LevelComparison`. See the interface.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Property

open E_t

module IntMap = Util.Coll.Im


(* What an identifier is, for the renaming. *)
type operator =
  | Variable of string
  | Declared of int  (* level *)
  | Defined of int  (* level *)

(* The operator declared at the position `pos` of `cx`, and its arity. The
result is nothing for a declaration that is not renamed and does not replace
another. *)
let operator_at (cx: ctx) (pos: int): (operator * int) option =
    let arity = function
        | Shape_expr -> 0
        | Shape_op n -> n in
    let n = Deque.size cx - pos in
    match (get_val_from_id cx n).core with
    | Fresh (_, _, Unknown, _) -> None
    | Fresh (_, shp, kind, _) ->
        Some (Declared (E_levels.kind_to_level kind), arity shp)
    | Flex name ->
        Some (Variable name.core, 0)
    | Defn ({core=Operator (_, e)}, _, _, _) ->
        let level = E_levels.level_of (cx_front cx n) e in
        begin match e.core with
        | Lambda (params, _) ->
            (* a declared operator takes only expressions *)
            if List.for_all (fun (_, shp) -> arity shp = 0) params then
                Some (Defined level, List.length params)
            else
                None
        | _ -> Some (Defined level, 0)
        end
    | Defn ({core=Recursive _ | Instance _ | Bpragma _}, _, _, _)
    | FreshTuply _ | Fact _ -> None


(* Whether the identifier declared at `pos1` of `cx1`, in the nested sequent,
can be renamed to the one declared at `pos2` of `cx2`. *)
let can_rename (cx1: ctx) (cx2: ctx) (pos1: int) (pos2: int): bool =
    match operator_at cx1 pos1, operator_at cx2 pos2 with
    | Some (Declared level1, arity1),
      Some ((Declared level2 | Defined level2), arity2) ->
        arity1 = arity2 && level2 <= level1
    | Some (Variable x, _), Some (Variable y, _) -> x = y
    | _ -> false


(* Whether each variable of the nested sequent is renamed to a variable that is
independent of what replaces the declarations before it. `mapping` goes from
the positions of `expr` to those of `goal`. *)
let variables_independent
        ~(n_shared: int) (cx2: ctx) (mapping: int IntMap.t): bool =
    IntMap.for_all (fun v w ->
        match operator_at cx2 w with
        | Some (Variable _, _) when v >= n_shared ->
            IntMap.for_all (fun pos1 pos2 ->
                pos1 >= v || pos2 < w
                || match operator_at cx2 pos2 with
                    | Some ((Declared 0 | Defined 0), _) -> true
                    | _ -> false) mapping
        | _ -> true) mapping


(* Whether `goal`, in the context `cx2`, results from the conclusion of `sq`,
in the context of the first `n_shared` hypotheses of `cx2`, by a renaming. *)
let compare ~(n_shared: int) (cx2: ctx) (sq: sequent) (goal: expr): bool =
    let cx1 = Deque.append (Deque.first_n cx2 n_shared) sq.context in
    let mapping = ref IntMap.empty in
    let correspond ~depth i j =
        let pos1 = Deque.size cx1 + depth - i in
        let pos2 = Deque.size cx2 + depth - j in
        match IntMap.find_opt pos1 !mapping with
        | Some pos -> pos = pos2
        | None ->
            let ok =
                if pos1 < n_shared then pos1 = pos2
                else can_rename cx1 cx2 pos1 pos2 in
            if ok then mapping := IntMap.add pos1 pos2 !mapping;
            ok in
    (* The assumptions of the nested sequent would have to be proved. So it
    must have none, and then its declarations can be instantiated one after
    the other, in the order in which they appear. *)
    let assumes h = match h.core with
        | Fact _ | Fresh (_, _, _, Bounded _) | FreshTuply _ -> true
        | Fresh (_, _, _, Unbounded) | Flex _ | Defn _ -> false in
    Deque.find sq.context assumes = None
    && E_eq.expr_with correspond sq.active goal
    && variables_independent ~n_shared cx2 !mapping


let check_level_change (cx: ctx) (e: expr): expr =
    match (E_levels.compute_level cx e).core with
    | Sequent sq ->
        let cx_goal = Deque.append cx sq.context in
        let proved = ref false in
        Deque.iter (fun i h ->
            match h.core with
            | Fact ({core=Sequent nested}, Visible, _) ->
                if not !proved then
                    proved := compare ~n_shared:(Deque.size cx + i)
                        cx_goal nested sq.active
            | _ -> ()) sq.context;
        if not !proved then
            failwith "LevelComparison proof directive did not succeed.\n";
        noprops (Sequent {sq with active = noprops (Internal TRUE)})
    | _ -> invalid_arg "Expr.LevelComparison.check_level_change"
