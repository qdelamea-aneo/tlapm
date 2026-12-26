(*
 * expr/e_action.ml --- expand action operators using quantification
 *)


(*


References
==========

[1] Leslie Lamport, Specifying Systems, Addison-Wesley, 2002
    https://lamport.azurewebsites.net/tla/book.html

[2] Leslie Lamport, TLA+ Version 2: A Preliminary Guide, 2018
    https://lamport.azurewebsites.net/tla/tla2-guide.pdf

[3] Leslie Lamport, TLA+2: A Preliminary Guide, 2014

[4] Leslie Lamport, Proving safety properties, 2019
    https://lamport.azurewebsites.net/tla/proving-safety.pdf

[5] Leslie Lamport, LevelSpec specification, from the repository `tlaplus` at:
    https://github.com/tlaplus/tlatools/src/tla2sany/semantic/LevelNode.java

*)



open Ext
open Property

module Subst = E_subst
module T = E_t
open E_t
module Visit = E_visit
module StringSet = Util.Coll.Ss


type set = (string, unit) Hashtbl.t
let temp_bound = "_"
(* Names of fresh constants, with the position in the context of the
declaration of the variable that each of them replaces. *)
type fresh_set = (string, int) Hashtbl.t
type bounds = (fresh_set * int) option
let param_name = "r#"
(* Not the names of any definition: see `Expr.T.enabled_wrapper_name`. *)
let enabled_op_name = E_t.enabled_wrapper_name
let cdot_op_name = E_t.cdot_wrapper_name
let enabled_cdot_to_op_name op =
    match op with
    | Internal ENABLED -> enabled_op_name
    | Internal Cdot -> cdot_op_name
    | _ -> assert false


(* Stores whether a (`\E` quantifier) node resulted from an `ENABLED` node. *)
let is_enabled : bool pfuncs =
    Property.make "Expr.Action.is_enabled"
(* Stores whether a (`\E` quantifier) node resulted from a `\cdot` node. *)
let is_cdot : bool pfuncs =
    Property.make "Expr.Action.is_cdot"
(* Stores the name of the variable that was replaced. *)
let variable_name : string pfuncs =
    Property.make "Expr.Action.variable_name"
(* `is_enabled` functions *)
let has_is_enabled x = Property.has x is_enabled
let get_is_enabled x = Property.get x is_enabled
let rm_is_enabled x = Property.remove x is_enabled
(* `is_cdot` functions *)
let has_is_cdot x = Property.has x is_cdot
let get_is_cdot x = Property.get x is_cdot
let rm_is_cdot x = Property.remove x is_cdot
(* `variable_name` functions *)
let has_variable_name x = Property.has x variable_name
let get_variable_name x = Property.get x variable_name
let rm_variable_name x = Property.remove x variable_name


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


exception SoundnessCheck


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
        failwith msg  (* SoundnessCheck *)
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


(* The forms of `ENABLED` and `\cdot` that module instantiation produces
==========================================================================

`ENABLED A` and `A \cdot B` of an instantiated module are rewritten before
the substitution is applied (Specifying Systems, Section 17.8): the
occurrences of the variables of the module that these operators bind are
replaced by the parameters of a `LAMBDA`. The results ("wrappers") are

    $EnabledWrapper(LAMBDA v1, ..., vn:  B)
    $CdotWrapper(LAMBDA v1, ..., vn:  <<B1, B2>>)

Meaning. The parameters are constants, and the wrappers denote

    \E v1, ..., vn:  ENABLED B
    \E v1, ..., vn:  B1 \cdot B2

So a prime that is left in `B` is bound by the wrapper, an expression
that is not under a prime in `B` or `B1` is evaluated in the current state,
an expression under a prime in `B1` and one that is not under a prime in
`B2` in the intermediate state, and an expression under a prime in `B2` in
the next state. (The body of the second wrapper is a pair, not a conjunction,
because this reading needs the two arguments.)

Only the variables of the module are replaced by parameters, because
`INSTANCE` replaces them by state functions, into which the operators do not
distribute. Whatever else can be given a value that is not constant later (a
parameter of the enclosing definition, a constant of the module, which a
parametrized `INSTANCE` can replace by a parameter, a definition that is not
expanded) remains as it is written, with its prime. See `rigid` in the class
`lambdify_action_operators`.

A wrapper is "clean" if `B` (`B1`) is a state-level expression and every
part of `B2` that is not constant is under a prime. Then it equals

    \E v1, ..., vn:  B          \E v1, ..., vn:  B1 /\ B2

which is how the back-ends and the replacement by quantifiers
(`replace_action_operators_with_quantifiers`) read every wrapper. So a
wrapper that is not clean must not reach them: `normalize_wrappers` writes
it as the quantified `ENABLED` or `\cdot` above, which the rest of the proof
manager handles as it does these operators in a module that is not
instantiated.

A wrapper is not clean after an operator of an instantiated module has been
applied to an argument that is not constant and that reaches the body of
the wrapper. For example, with `D(p) == ENABLED (x' = 0 /\ p' = 1)` in the
module, `I!D(z)` is `\E x_1:  ENABLED (x_1 = 0 /\ z' = 1)`.
*)
type wrapper = {
    w_enabled: bool;  (* `ENABLED`, otherwise `\cdot` *)
    w_op: expr;
    w_lambda: expr;
    w_signature: (Util.hint * shape) list;
    w_body: expr;
    (* `false` for the form that exists only within
    `lambdify_action_operators#expand`: the first parameter is `temp_bound`
    and the indices in the body do not count the parameters yet *)
    w_shifted: bool;
}


let wrapper_of (e: expr): wrapper option =
    let make w_enabled w_op w_lambda =
        match w_lambda.core with
        | Lambda (w_signature, w_body) ->
            let w_shifted = match w_signature with
                | (nm, _) :: _ -> nm.core <> temp_bound
                | [] -> true in
            Some {w_enabled; w_op; w_lambda; w_signature; w_body; w_shifted}
        | _ -> None in
    match e.core with
    | Apply ({core=Internal ENABLED} as op, [lambda]) ->
        make true op lambda
    | Apply ({core=Internal Cdot} as op, [lambda]) ->
        make false op lambda
    | Apply ({core=Opaque s} as op, [lambda]) when s = enabled_op_name ->
        make true op lambda
    | Apply ({core=Opaque s} as op, [lambda]) when s = cdot_op_name ->
        make false op lambda
    | _ -> None


let wrapper_cx (cx: T.ctx) (w: wrapper): T.ctx =
    (* The context of the body of `w`. The parameters are constants. *)
    if w.w_shifted then
        Deque.append_list cx (List.map
            (fun (nm, shp) -> Fresh (nm, shp, Constant, Unbounded) @@ nm)
            w.w_signature)
    else
        cx


let wrapper_with_body (w: wrapper) (e: expr) (body: expr): expr =
    (* The wrapper `e` with a new body. *)
    Apply (w.w_op, [Lambda (w.w_signature, body) @@ w.w_lambda]) @@ e


let cdot_wrapper_parts (body: expr): (expr * expr) option =
    match body.core with
    | Tuple [b1; b2] -> Some (b1, b2)
    | _ -> None


let wrapper_to_operator (w: wrapper) (e: expr): expr =
    (* Write the wrapper `e` with the operator `ENABLED` or `\cdot`:
    `\E v1, ..., vn:  ENABLED B`. This is its meaning in all cases. *)
    assert w.w_shifted;
    let bounds = List.map
        (fun (nm, _) -> (nm, Constant, No_domain)) w.w_signature in
    let core =
        if w.w_enabled then
            Apply (Internal ENABLED @@ w.w_op, [w.w_body])
        else match cdot_wrapper_parts w.w_body with
            | Some (b1, b2) -> Apply (Internal Cdot @@ w.w_op, [b1; b2])
            | None ->
                Util.eprintf ~at:e "%s"
                    "Unexpected form of an instantiated `\\cdot`.";
                failwith "Expr.Action.wrapper_to_operator" in
    let e_ = noprops (Quant (Exists, bounds, noprops core)) in
    match Util.query_locus e with
    | Some locus -> Util.set_locus e_ locus
    | None -> e_


let recompute_level cx e =
    E_levels.compute_level cx (E_levels.rm_expr_level cx e)


let level_of cx e =
    if E_levels.has_level e then
        E_levels.get_level e
    else
        E_levels.get_level (E_levels.compute_level cx e)


(* Where an expression is evaluated, relative to the operators `ENABLED`
and `\cdot` (or their wrappers) around it:

- `Free`: in a state of the step at which the whole formula is evaluated;
- `Cur`: as `Free`, but within the operator, which binds the primed variables
    of the expression. Correct for a state-level expression;
- `Bnd`: in a state that the operator binds. Correct for a constant.

The order is `Bnd < Cur < Free`. *)
type position = Bnd | Cur | Free


let param_positions_fwd: (T.ctx -> int -> position array) ref =
    ref (fun _ _ -> [| |])


(* Visit an expression with the positions of its parts. The state is the
pair of the position of what is not under a prime, and of what is. *)
class virtual position_visitor =
    object (self: 'self)
    inherit [position * position] Visit.iter as super

    (* An identifier, or an operator applied to arguments. *)
    method virtual leaf: (position * position) -> T.ctx -> expr -> unit

    (* An operator that binds or primes, other than a wrapper. *)
    method action_operator (cx: T.ctx) (e: expr) = ()

    method expr (((u, p), cx) as scx) e =
        let inner = (min u Cur, Bnd) in
        match wrapper_of e with
        | Some w ->
            let cx_ = wrapper_cx cx w in
            if w.w_enabled then
                self#expr (inner, cx_) w.w_body
            else begin match cdot_wrapper_parts w.w_body with
                | Some (b1, b2) ->
                    self#expr (inner, cx_) b1;
                    self#expr ((Bnd, p), cx_) b2
                | None ->
                    self#expr ((Bnd, Bnd), cx_) w.w_body
            end
        | None ->
        match e.core with
        | Apply ({core=Internal (Prime | StrongPrime)}, [a]) ->
            self#expr ((p, Bnd), cx) a
        | Apply ({core=Internal UNCHANGED}, [a]) ->
            self#action_operator cx e;
            self#expr ((min u p, Bnd), cx) a
        | Apply ({core=Internal ENABLED}, [a]) ->
            self#action_operator cx e;
            self#expr (inner, cx) a
        | Apply ({core=Internal Cdot}, [a; b]) ->
            self#action_operator cx e;
            self#expr (inner, cx) a;
            self#expr ((Bnd, p), cx) b
        | Sub (_, a, v)
        | Tsub (_, a, v) ->
            self#action_operator cx e;
            self#expr scx a;
            self#expr ((min u p, Bnd), cx) v
        | Fair (_, v, a) ->  (* contains `ENABLED <<a>>_v` *)
            self#action_operator cx e;
            self#expr (inner, cx) a;
            self#expr ((Bnd, Bnd), cx) v
        | Ix _ ->
            self#leaf (u, p) cx e
        | Apply ({core=Ix n}, args) ->
            self#leaf (u, p) cx e;
            (* An operator can itself put an argument in the scope of
            `ENABLED` or `\cdot`. *)
            let positions = !param_positions_fwd cx n in
            let known = (Array.length positions = List.length args) in
            List.iteri
                (fun i arg ->
                    let scx_ =
                        if not known then scx
                        else match positions.(i) with
                            | Free -> scx
                            | Cur -> (inner, cx)
                            | Bnd -> ((Bnd, Bnd), cx) in
                    self#expr scx_ arg)
                args
        | _ -> super#expr scx e
end


let head_index (e: expr): int =
    match e.core with
    | Ix n
    | Apply ({core=Ix n}, _) -> n
    | _ -> assert false


(* The least position of the occurrences of the declaration at `target`
(counted from the front of the context). *)
class position_collector (target: int) =
    object (self: 'self)
    inherit position_visitor as super

    val mutable result: position = Free

    method result = result

    method leaf (u, p) cx e =
        let n = head_index e in
        let pos = Deque.size cx - n in
        if pos = target then
            result <- min result u
        else if pos > target then
            match (T.get_val_from_id cx n).core with
            | Defn ({core=Operator (_, body) | Bpragma (_, body, _)},
                    _, _, _) ->
                (* A definition of a `LET` in the scope of the declaration.
                What it mentions is evaluated where it is used. *)
                self#expr ((u, p), T.cx_front cx n) body
            | _ -> ()
end


let positions_memo: (hyp * position array) list ref = ref []


let lambda_positions
        (cx: T.ctx)
        (params: (Util.hint * shape) list)
        (body: expr):
            position array =
    (* For each parameter of `LAMBDA params:  body`, the least position at
    which `body` evaluates it. *)
    let base = Deque.size cx in
    let cx_ = Deque.append_list cx (List.map
        (fun (v, shp) -> Fresh (v, shp, Unknown, Unbounded) @@ v)
        params) in
    Array.of_list (List.mapi
        (fun i _ ->
            let visitor = new position_collector (base + i) in
            visitor#expr ((Free, Free), cx_) body;
            visitor#result)
        params)


let param_positions (cx: T.ctx) (n: int): position array =
    (* The positions of the parameters of the operator `Ix n`, or the empty
    array if it is not a defined operator with parameters. *)
    let hyp = T.get_val_from_id cx n in
    match Stdlib.List.assq_opt hyp !positions_memo with
    | Some positions -> positions
    | None ->
        let positions = match hyp.core with
            | Defn ({core=Operator (_, {core=Lambda (params, body)})
                    | Bpragma (_, {core=Lambda (params, body)}, _)},
                    _, _, _) ->
                lambda_positions (T.cx_front cx n) params body
            | _ -> [| |] in
        positions_memo := (hyp, positions) :: !positions_memo;
        positions


let () = param_positions_fwd := param_positions


let operator_binds_parameter (cx: T.ctx) (arg: expr): bool =
    (* Whether `arg` is an operator that evaluates one of its parameters
    within `ENABLED` or `\cdot`. *)
    let any positions = Array.exists (fun k -> k <> Free) positions in
    match arg.core with
    | Lambda (params, body) -> any (lambda_positions cx params body)
    | Ix m -> any (param_positions cx m)
    | _ -> false


(* Whether a wrapper met while a module is instantiated can remain a wrapper:
nothing in its body is still to be bound, by the wrapper or by an operator
around it, in a way that the substitution of `INSTANCE` would spoil. The
variables (and the expressions that can hide a variable) must be at
positions where they are evaluated in the current state, or in the next
state for the second argument of `\cdot`. *)
class settled_visitor =
    object (self: 'self)
    inherit position_visitor as super

    val mutable settled: bool = true

    method is_settled (cx: T.ctx) (e: expr): bool =
        settled <- true;
        self#expr ((Free, Free), cx) e;
        settled

    method action_operator cx e =
        settled <- false

    method leaf (u, _) cx e =
        if u <> Free then begin
        let hyp = T.get_val_from_id cx (head_index e) in
        match hyp.core with
        | Flex _ ->
            if u = Bnd then settled <- false
        | Fresh (_, _, kind, _) ->
            begin match kind with
            | Constant | Unknown -> ()
            | State -> if u = Bnd then settled <- false
            | Action | Temporal -> settled <- false
            end
        | Defn _ ->
            let level = level_of cx e in
            if level >= 2 || (u = Bnd && level >= 1) then
                settled <- false
        | _ -> ()
        end
end


let wrapper_settled (cx: T.ctx) (e: expr): bool =
    let visitor = new settled_visitor in
    visitor#is_settled cx e


let exists_free_identifier
        (cx: T.ctx)
        (e: expr)
        (test: T.ctx -> int -> expr -> bool):
            bool =
    (* Whether `test cx n e'` holds for an occurrence `e' = Ix n` of an
    identifier that is not declared within `e`. *)
    let root = Deque.size cx in
    let found = ref false in
    let visitor =
        object (self: 'self)
        inherit [unit] Visit.iter as super

        method expr (((), cx) as scx) e =
            if not !found then
            match wrapper_of e with
            | Some w -> self#expr ((), wrapper_cx cx w) w.w_body
            | None ->
            match e.core with
            | Ix n ->
                if (Deque.size cx - n) < root && test cx n e then
                    found := true
            | _ -> super#expr scx e
    end in
    visitor#expr ((), cx) e;
    !found


let has_free_unknown (cx: T.ctx) (e: expr): bool =
    (* Whether `e` mentions a parameter of unknown level that is declared
    outside `e` (a parameter of a `LAMBDA`). *)
    exists_free_identifier cx e
        (fun cx n _ ->
            match (T.get_val_from_id cx n).core with
            | Fresh (_, _, Unknown, _) -> true
            | _ -> false)


let drop_rigid_primes (cx: T.ctx) (e: expr): expr =
    (* Replace `a'` by `a` in the body `e` of a wrapper, for each constant
    expression `a`. `e` has level information, and its context `cx` is the
    context of a proof obligation: what `cx` declares as a constant is
    one. *)
    let visitor =
        object (self: 'self)
        inherit [unit] Visit.map as super

        method expr (((), cx) as scx) e =
            match wrapper_of e with
            | Some w when w.w_shifted -> e  (* has been normalized *)
            | _ ->
            match e.core with
            | Apply ({core=Internal (Prime | StrongPrime)}, [a])
                    when (level_of cx a) = 0 && not (has_free_unknown cx a) ->
                a
            | _ -> super#expr scx e
    end in
    visitor#expr ((), cx) e


let next_state_only (cx: T.ctx) (e: expr): bool =
    (* Whether every part of `e` that is not constant is under a prime. `e`
    has level information. *)
    let ok = ref true in
    let visitor =
        object (self: 'self)
        inherit [unit] Visit.iter as super

        method expr (((), cx) as scx) e =
            if !ok then
            match wrapper_of e with
            | Some w -> self#expr ((), wrapper_cx cx w) w.w_body
            | None ->
            match e.core with
            | Apply ({core=Internal (Prime | StrongPrime)}, _) -> ()
            | Ix n
            | Apply ({core=Ix n}, _) ->
                begin match (T.get_val_from_id cx n).core with
                | Fresh (_, _, Constant, _) -> ()
                | Defn _ -> if (level_of cx e) > 0 then ok := false
                | _ -> ok := false
                end;
                begin match e.core with
                | Apply (_, args) -> List.iter (self#expr scx) args
                | _ -> ()
                end
            | _ -> super#expr scx e
    end in
    visitor#expr ((), cx) e;
    !ok


let wrapper_clean (cx: T.ctx) (w: wrapper): bool =
    (* Whether the wrapper `w` is clean (see above). `cx` is the context of
    its body, which has level information. *)
    if w.w_enabled then
        (level_of cx w.w_body) <= 1
    else match cdot_wrapper_parts w.w_body with
        | Some (b1, b2) ->
            (level_of cx b1) <= 1 && next_state_only cx b2
        | None -> false


(* Make the wrappers of a proof obligation clean: remove the primes of
constants from their bodies, and write a wrapper that is still not clean
with the operator `ENABLED` or `\cdot`. The state is whether the expression
is the body of a definition of the context (which is hidden, the others
have been expanded): the meaning of a wrapper there depends on the arguments
of the operator, so it is left as it is. *)
class wrapper_normalizer =
    object (self: 'self)
    inherit [bool] Visit.map as super

    method expr ((indef, cx) as scx) e =
        match wrapper_of e with
        | Some w when w.w_shifted ->
            let cx_ = wrapper_cx cx w in
            let body = self#expr (indef, cx_) w.w_body in
            let body = recompute_level cx_ body in
            let body = drop_rigid_primes cx_ body in
            let body = recompute_level cx_ body in
            let w = {w with w_body=body} in
            let e = wrapper_with_body w e body in
            if indef || wrapper_clean cx_ w then
                e
            else
                wrapper_to_operator w e
        | _ -> super#expr scx e

    method hyp ((_, cx) as scx) h =
        match h.core with
        | Defn (df, wd, vis, ex) ->
            let df = self#defn (true, cx) df in
            let h = Defn (df, wd, vis, ex) @@ h in
            (self#adj scx h, h)
        | _ -> super#hyp scx h
end


let has_wrapper (cx: T.ctx) (e: expr): bool =
    let found = ref false in
    let visitor =
        object (self: 'self)
        inherit [unit] Visit.iter as super

        method expr scx e =
            if not !found then
            match e.core with
            | Apply ({core=Opaque s}, _) when T.is_action_wrapper_name s ->
                found := true
            | _ -> super#expr scx e
    end in
    visitor#expr ((), cx) e;
    !found


let normalize_wrappers (cx: T.ctx) (e: expr): expr =
    (* See the class `wrapper_normalizer`. The result has no level
    information. *)
    if has_wrapper cx e then begin
        positions_memo := [];
        let visitor = new wrapper_normalizer in
        let e = visitor#expr (false, cx) e in
        E_levels.rm_expr_level cx e
    end else
        e



class auto_expansion_of_defs =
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
        positions_memo := [];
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

    (* A wrapper (see "The forms of `ENABLED` and `\cdot` that module
    instantiation produces" above).

    The wrapper has been produced by an earlier call (for a definition of
    an instantiated module, or for an earlier unit of the module that is
    being instantiated now), and occurs here in a definition that this call
    has expanded, or directly. It is first brought to a form that the other
    cases and `lambdify_action_operators` can read:

    - in a proof obligation, to a clean wrapper;
    - in a module that is being instantiated, to a settled wrapper
      (`settled_visitor`): the substitution has not been applied yet, so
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
    have been written with the operator (`normalize_wrappers`). *)
    method private wrapper ((_, cx) as scx) e w =
        let again e =
            let e = recompute_level cx e in
            self#expr scx e in
        if not w.w_shifted then
            e
        else if _instantiation then begin
            if wrapper_settled cx e then
                self#wrapper_body scx e w
            else
                again (wrapper_to_operator w e)
        end else begin
            let e = normalize_wrappers cx e in
            match wrapper_of e with
            | None -> again e
            | Some _ ->
                let e = recompute_level cx e in
                begin match wrapper_of e with
                | Some w ->
                    self#check_wrapper_parameters cx e w;
                    self#wrapper_body scx e w
                | None -> assert false
                end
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
            if w.w_enabled then _expand_enabled else _expand_cdot in
        let benign = _benign_from in
        if replaced then
            ignore (exists_free_identifier cx e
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
        let cx_ = wrapper_cx cx w in
        let body = self#new_scope (fun () -> self#expr (level, cx_) w.w_body) in
        wrapper_with_body w e body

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
    (`param_positions`), and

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
            let positions = param_positions cx n in
            (Array.length positions = List.length args)
            && List.exists (fun x -> x) (List.mapi
                (fun i arg ->
                    let level = level_of cx arg in
                    let too_high = match positions.(i) with
                        | Free -> false
                        | Cur -> level >= 2
                        | Bnd ->
                            if _instantiation then level >= 1
                            else level >= 2 in
                    too_high || operator_binds_parameter cx arg)
                args)
        | _ -> false

    method expr (((level: int option), cx) as scx) e =
        let (opname, pfdirective) = self#names in
        let expand_def hyp expr = expand_definition
            hyp expr
            ~active_expansion:active_expansion
            ~opname:opname
            ~pfdirective:pfdirective
            in
        match wrapper_of e with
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
                            (* raise SoundnessCheck *)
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


let expand_definitions ?(instantiation=false) cx e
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
    let visitor = new auto_expansion_of_defs in
    visitor#expand cx e
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot
        ~autouse:autouse
        ~instantiation:instantiation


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
            let expr = Opaque fresh @@ e in  (* could use `noprops` *)
            assign expr variable_name name.core
        | Fact _ -> assert false
        | _ -> e


let apply_conj (args: expr list): expr = match args with
    (* Conjoin `args`. Return head if `args` is a singleton. *)
    | [] -> assert false
    | [arg] -> arg
    | _ ->
        (*
        let op = noprops (Internal Conj) in
        let conj = Apply (op, args) in
        *)
        let conj = List (And, args) in
        noprops conj


let annotate_bounds bounds signature =
    let params = List.map (fun (p, _) -> p) signature in
    let annotate_bound (bound: E_t.bound) (h: Util.hint) =
        let name = E_t.name_of_bound bound in
        assert (has_variable_name h);
        let flex_name = get_variable_name h in
        let name = assign name variable_name flex_name in
        let bound = Visit.rename_bound bound name in
        bound in
    List.map2 annotate_bound bounds params


(* This implementation of `make_quantifier` differs in that that shifting of
indices is applied after all new quantifiers have been introduced,
by calling the function `shift_indices` below, instead of calling the
function `app_expr` when each quantifier is introduced, which would
result in quadratic (instead of linear) time complexity.
*)
let make_quantifier
        (fresh_names: string list)
        (expr: expr):
            expr =
    (* Return quantified expression `\E fresh_names:  expr`. *)
    if (List.length fresh_names) = 0 then
        expr  (* no bound constants *)
    else begin
        let temp_names = temp_bound :: fresh_names in
        let bounds = E_t.From_string.make_const_decls temp_names in
        (*
        (* This call to `app_expr` is present in `Expr.Action` and
        `Expr.Action_iter`.
        The effect of this call to `app_expr` is obtained by calling the
        function `shift_indices` below and the method `E_anon.anon#expr`
        from the method `expansion_of_action_operators#expand` below.
        *)
        let n_bounds = List.length bounds in
        let new_expr = app_expr (shift n_bounds) expr in
        let core = Quant (Exists, bounds, new_expr) in
        *)
        let core = Quant (Exists, bounds, expr) in
        noprops core
        (* TODO: consider representing as a location that
            this node replaces an expression `Apply (op, expr)`. *)
    end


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


class inverse_mapping =
    object (self: 'self)
    inherit [unit] Visit.map_visible_hyp as super

    method expr (((), cx) as scx) e =
        match e.core with
        | Quant (Exists, bounds, expr) when has_is_enabled e ->
            (* map `bounds_` *)
            let rename_bound bound =
                let name = E_t.name_of_bound bound in
                assert (has_variable_name name);
                let flex_name = get_variable_name name in
                let flex_name = List.hd (String.split_on_char '#' flex_name) in
                let flex_name = flex_name ^ "__Primed" in
                let new_name = noprops flex_name in
                (* Could assign param name.
                The param name is known by the index in the parameter list,
                so normalization of signature could be re-applied.
                *)
                Visit.rename_bound bound new_name in
            let bounds_ = List.map rename_bound bounds in
            (* `expr` has indices referring to the bounds,
            so no renaming needed there
            *)
            Quant (Exists, bounds_, expr) @@ e
        | _ -> super#expr scx e
end


let invert_renaming cx expr =
    let visitor = new inverse_mapping in
    let expr_ = visitor#expr ((), cx) expr in
    commute_exists_disjunction cx expr_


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
        let temp_names = [temp_bound; param_name ^ "0"] in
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
        let temp_names = temp_bound :: fresh_names in
            (* `temp_bound` used to avoid double index shifts in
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
                    when nm.core = temp_bound ->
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
    (*
    let n = List.length signature_ in
    assert (n >= 1);
    let names = List.init n (fun i -> param_name ^ string_of_int i) in
    *)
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
    let params = List.map (fun (p, _) -> p.core) signature_ in
    let mk_parameter name flex_name =
        let h = noprops name in
        (* store name for inverse renaming *)
        let h = assign h variable_name flex_name in
        let shp = Shape_expr in
        (h, shp) in
    List.map2 mk_parameter names params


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
            assert (fst.core <> temp_bound);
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
    `auto_expansion_of_defs`. *)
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

    The `Lambda` node introduced by this class formalizes the
    effect obtained by `"_"` in the class `expansion_of_action_operators`.
    The result is less efficient (by a constant), because of the additional
    nodes being created. The function `shift_indices` has been rewritten in
    the same way, detecting the pattern:

    ```ocaml
    Apply({core=Internal ENABLED}, [arg])
        when arg.core = Lambda (sig, expr)
    ```

    instead of a quantifier with `"_"` as first bound constant.
    The function result is the function `shift_indices_after_lambdify`
    that replaces the application and `Lambda` nodes with a `Quant` node.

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

    (* Whether the value of `e` is the same in all states, also after the
    substitution of `INSTANCE` if the expression belongs to a module that is
    being instantiated, and after the operator that is defined is applied
    to arguments. `e` is the result of this class for an expression under a
    prime that `ENABLED` or `\cdot` binds: the variables in `e` have been
    replaced by constants.

    Then `e'` equals `e` and the prime is omitted. Otherwise the prime stays
    with the rest of `e`, see "The forms of `ENABLED` and `\cdot` that module
    instantiation produces" above.

    In a proof obligation the only identifiers of `e` are constants and
    definitions of constant level (those of a higher level have been
    expanded, and the parameters of a `LAMBDA` have been refused, see
    `auto_expansion_of_defs`). In a module that is being instantiated, the
    constants of the module can be replaced by parameters, and the
    definitions depend on them; with the parameters of the definition
    itself, all of these can be given any value later. *)
    method private rigid (cx: T.ctx) (e: expr): bool =
        not (exists_free_identifier cx e
            (fun cx n _ ->
                match (T.get_val_from_id cx n).core with
                | Fresh (_, _, Constant, _) ->
                    _instantiation && (Deque.size cx - n) < _base
                | Defn _ -> _instantiation
                | _ -> true))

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
            (* make_quantifier fresh_names expr *)
            let core = lambdify_action_operator op fresh_names expr in
            core @@ e  (* properties of `e` used because `op` below
                (`ENABLED` or `\cdot`) remains after lambdification.
                The operator is replaced when replacing by quantification.
                At that replacement `noprops` is used to annotate the
                quantifier syntax nodes.
                *)
            in
        match wrapper_of e with
        | Some w ->
            (* A wrapper from an earlier call. `auto_expansion_of_defs` has
            made sure that it is clean or settled, so that each part of its
            body is evaluated where the wrapper is, with respect to the
            operators around it: outside their scope no variable of the
            body is bound, and within it the variables are bound as they
            are anywhere else in the scope. The body can contain `ENABLED`
            and `\cdot` themselves (a wrapper in it that was not clean). *)
            if w.w_shifted then begin
                let cx_ = wrapper_cx cx w in
                let body = self#expr ((a, b), cx_) w.w_body in
                wrapper_with_body w e body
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
                if self#rigid cx arg_ then
                    arg_  (* omit prime *)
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
            let bounds = annotate_bounds bounds signature in
            let scope = true in
            let cx_ =
                let lambda_hyps = List.map
                    (fun (name, shp) ->
                        Fresh (name, shp, Unknown, Unbounded) @@ name)
                    signature in
                Deque.append_list cx lambda_hyps in
            (* The wrappers are clean here (`auto_expansion_of_defs`), so
            the conjunction of the two arguments of `\cdot` is its
            meaning. *)
            let expr =
                if op_name = cdot_op_name then
                    match cdot_wrapper_parts expr with
                    | Some (b1, b2) -> noprops (List (And, [b1; b2]))
                    | None -> expr
                else
                    expr in
            let expr_ = self#expr (scope, cx_) expr in
            let core = Quant (Exists, bounds, expr_) in
            let expr_ = noprops core in
            let expr_ = if op_name = enabled_op_name then
                    assign expr_ is_enabled true
                else
                    assign expr_ is_cdot true
                in
            expr_ in
        match e.core with
        | Apply ({core=Opaque op_name},
                [{core=Lambda (signature, expr)}])
                    when _expand_enabled && (op_name = enabled_op_name) ->
            replace_with_quantifier op_name signature expr
        | Apply ({core=Opaque op_name},
                [{core=Lambda (signature, expr)}])
                    when _expand_cdot && (op_name = cdot_op_name) ->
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
        (* The warnings in the following two pattern cases are the same
        in the class `expansion_of_action_operators`.
        *)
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


class shift_indices =
    object (self: 'self)
    inherit Subst.map_visible_hyp as super
    (* Add to de Bruijn indices shift from newly introduced quantifiers. *)

    (* In the call to the normalization step in `Subst.map#expr`,
    in the pattern case for `Apply`, if `Lambda`s have been already normalized,
    then `self#expr` is not recursively called.
    *)

    method expr
            (s: Subst.sub)
            (oe: expr):
                expr =
        match oe.core with
        | Quant (Exists, (nm, _, _) :: bs, expr)
                when nm.core = temp_bound ->
            assert ((List.length bs) >= 1);
            let n = List.length bs in
            let s = Subst.compose s (Subst.shift n) in
            (*
            let oe_ = Quant (Exists, bs, expr) @@ oe in
            super#expr s oe_

            The above two lines were an error, because `super#expr`
            will modify only indices that are larger than `n`
            (see the first pattern case for `Bump` in `Expr.Subst.app_ix`),
            as if the indices were already counting the bounds in `bs`.
            This is due to the `bumpn n s` in `super#bounds`.
            *)
            (* `bs` is unchanged because there are no domain bounds in `bs`. *)
            (* Note that `self#expr` is called on `expr`,
            instead of `super#expr`. *)
            let expr_ = self#expr s expr in
            let core = Quant (Exists, bs, expr_) in
            noprops core
        | _ -> super#expr s oe
end


let shift_indices (e: expr): expr =
    (* Wraps the class `shift_indices`. *)
    let visitor = new shift_indices in
    let s = Subst.shift 0 in
    visitor#expr s e


(* Replace the operators `ENABLED` and `\cdot` with `\E` quantifiers. *)
class expansion_of_action_operators =
    object (self: 'self)
    inherit [bounds * bounds] Visit.map_visible_hyp as super

    val mutable _expand_enabled: bool = false
    val mutable _expand_cdot: bool = false

    method expand
            (cx: T.ctx)
            (e: expr)
            ~(expand_enabled: bool)
            ~(expand_cdot: bool):
                expr =
        assert (expand_enabled || expand_cdot);
        _expand_enabled <- expand_enabled;
        _expand_cdot <- expand_cdot;
        let e_ =
            let scope = (None, None) in
            self#expr (scope, cx) e in
        let e_ = shift_indices e_ in
        E_anon.anon#expr ([], cx) e_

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
        let make_pair h = Some (h, depth_) in
        (*
        (* `recurse` is used by the commented pattern cases. *)
        let recurse a b arg =
            let scope = (a, b) in
            self#expr (scope, cx) arg in
        *)
        let recurse_ a b = function
            | None -> []
            | Some arg ->
                let scope = (a, b) in
                [self#expr (scope, cx) arg] in
        let expand arg1 arg2 =
            let h: fresh_set = Hashtbl.create 16 in
                (* same set used for both arguments of `\cdot`,
                so that no need to compute a union of two sets
                that would result from recursing for the two arguments
                of `\cdot`.
                *)
                (* (depth + 1) is needed in first argument because
                otherwise `ENABLED (x' /\ ENABLED x')` results in:
                `\E x#1:  x#1 /\ \E x#1:  x#1`
                because the incrementing would be performed only at primes.

                The depth is paired with the set of bounds because of
                the above example and the example
                `ENABLED (TRUE \cdot x')`
                which would increment depth in the second argument of `\cdot`,
                and then need to decrement depth in order to bind the `x'`
                correctly by `ENABLED`.
                *)
            let t = make_pair h in
            let arg1_ = recurse_ a t arg1 in
            let arg2_ = recurse_ t b arg2 in
            let fresh_names = E_visit.set_to_list h in
            let expr = apply_conj (List.append arg1_ arg2_) in
            make_quantifier fresh_names expr
            in
        match e.core with
        | Apply ({core=Internal ENABLED}, [arg1]) when _expand_enabled ->
            expand (Some arg1) None
        | Apply ({core=Internal Cdot}, [arg1; arg2]) when _expand_cdot ->
            expand (Some arg1) (Some arg2)
        (*
        (* This pattern case is equivalent to the first two cases. *)
        | Apply ({core=Internal ((ENABLED | Cdot) as op)}, arg1 :: args)
                when ((op = ENABLED) && _expand_enabled) ||
                     ((op = Cdot) && _expand_cdot) -> begin
            let h: set = Hashtbl.create 16 in
            let t = make_pair h in
            let arg1_ = recurse a t arg1 in
            let expr = match op with
                | ENABLED -> assert (args = []); arg1_
                | Cdot -> assert ((List.length args) = 1);
                    let arg2_ = recurse t b (List.hd args) in
                    apply_conj [arg1_; arg2_]
                | _ -> assert false in
            let fresh_names = E_visit.set_to_list h in
            make_quantifier fresh_names expr
            end
        *)
        (*
        (* This pattern case is equivalent to the first pattern case. *)
        | Apply ({core=Internal ENABLED}, [arg1])
                when _expand_enabled -> begin
            let h: set = Hashtbl.create 16 in
            let t = make_pair h in
            let expr = recurse a t arg1 in
            let fresh_names = E_visit.set_to_list h in
            make_quantifier fresh_names expr
            end
            (* Expression levels are not needed here,
            because definition expansion has been completed by this point.
            Level information could be removed or recomputed before returning
            from the root of the recursion.
            *)
        *)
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
        (* This pattern case is equivalent to the second pattern case. *)
        (*
        | Apply ({core=Internal Cdot}, [arg1; arg2])
                when _expand_cdot -> begin
            let h: set = Hashtbl.create 16 in
            let t = make_pair h in
            let arg1_ = recurse a t arg1 in
            let arg2_ = recurse t b arg2 in
            let expr = apply_conj [arg1_; arg2_] in
            let fresh_names = E_visit.set_to_list h in
            make_quantifier fresh_names expr
            end
        *)
        (*
        (* This pattern case is equivalent to the second pattern case. *)
        | Apply ({core=Internal Cdot}, [arg1; arg2])
                when _expand_cdot -> begin
            let arg2_a: set = Hashtbl.create 16 in
            let arg1_b: set = Hashtbl.create 16 in
            (* replace primed vars in `arg1` *)
            let arg1_ = recurse a (make_pair arg1_b) arg1 in
            (* replace unprimed vars in `arg2` *)
            let arg2_ = recurse (make_pair arg2_a) b arg2 in
            let expr = apply_conj [arg1_; arg2_] in
            (* merge the sets `arg2_a` and `arg1_b` *)
            let union h1 h2 =
                let add x _ =
                    if not (Hashtbl.mem h1 x) then Hashtbl.add h1 x () in
                Hashtbl.iter add h2 in
            union arg2_a arg1_b;
            let fresh_names = E_visit.set_to_list arg2_a in
            (* replace `\cdot` with `\E` and conjunction *)
            make_quantifier fresh_names expr
            end
        *)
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
        | Apply ({core=Internal Prime} as op, [arg]) -> begin
            let arg_ =
                let scope = (b, None) in
                self#expr (scope, cx) arg in
            match b with
            | None -> Apply (op, [arg_]) @@ e
            | _ -> arg_  (* omit prime *)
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


let collect_vars cx e primed =
    let found_hidden = ref false in
    let visitor =
        object (self: 'self)
        inherit [(set option) * (set option)]
            E_visit.iter_visible_hyp as super

        method expr (((a, b), cx) as scx) e =
            let inscope = ((a, b) <> (None, None)) in
            let recurse_ a b = function
                | None -> ()
                | Some arg ->
                    let scope = (a, b) in
                    self#expr (scope, cx) arg in
            let expand arg1 arg2 =
                recurse_ a None arg1;
                recurse_ None b arg2
                in
            match e.core with
            | Apply ({core=Internal Prime}, [arg]) ->
                let scope = (b, None) in
                self#expr (scope, cx) arg
            | Ix n ->
                begin
                assert (n >= 1);
                let hyp = E_t.get_val_from_id cx n in
                let prime_scope = match a with
                    | None -> false
                    | _ -> true in
                match hyp.core with
                    | Flex name ->
                        let var_name = name.core in
                        begin
                        match a with
                        | None -> ()
                        | Some primed_vars ->
                            Hashtbl.replace primed_vars var_name ()
                        end
                    | Fresh (_, _, kind, _) ->
                        begin
                        match kind with
                        | Constant -> ()
                        | State -> if prime_scope then
                            found_hidden := true
                        | Action
                        | Temporal
                        | Unknown -> if inscope then
                            found_hidden := true
                        end
                    | Defn (_, _, Hidden, _) ->
                        let e_level = E_levels.get_level e in
                        if (
                                (prime_scope && (e_level >= 1)) ||
                                ((not prime_scope) && (e_level >= 2))) then
                            found_hidden := true
                    | _ -> ()
                end
            | Apply ({core=Internal ENABLED}, [arg1]) ->
                expand (Some arg1) None
            | Apply ({core=Internal Cdot}, [arg1; arg2]) ->
                expand (Some arg1) (Some arg2)
            | Apply ({core=Internal UNCHANGED}, _)
            | Sub _
                    when inscope ->
                let e_ = expand_propositional_action_operators e in
                self#expr scx e_
            | _ -> super#expr scx e
    end
    in
    let primed_vars = Hashtbl.create 16 in
    let scx = if primed then
            ((None, Some primed_vars), cx)
        else
            ((Some primed_vars, None), cx) in
    visitor#expr scx e;
    if !found_hidden then
        None
    else
        Some (E_visit.set_to_list primed_vars)


let collect_unprimed_vars cx e =
    collect_vars cx e false


let collect_primed_vars cx e =
    collect_vars cx e true


let enabled_axioms cx expr =
    let expr = E_levels.compute_level cx expr in

    (* TODO: consider including equality (constructor `Eq`)
    in addition to equivalence
    *)
    let check_active cx_goal expr =
        begin
        let core = match expr.core with

        (* ------------------------------------------------
        ENABLED commutes with existential quantification

            ENABLED (\E i \in S:  A(i)) <=> \E i \in S:  ENABLED A(i)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED}, [
                {core=Quant (
                    Exists,
                    [(nm_a, Constant, Domain dom_a)],
                    {core=Apply (a, [{core=Ix 1}])})}
                ])};
            {core=Quant (
                    Exists,
                    [(nm_b, Constant, Domain dom_b)],
                    {core=Apply ({core=Internal ENABLED},
                        [{core=Apply (b, [{core=Ix 1}])}])})}
            ])
        (* (\E i \in S:  ENABLED A(i)) <=> ENABLED (\E i \in S:  A(i)) *)
        | Apply ({core=Internal Equiv}, [
            {core=Quant (
                    Exists,
                    [(nm_b, Constant, Domain dom_b)],
                    {core=Apply ({core=Internal ENABLED},
                        [{core=Apply (b, [{core=Ix 1}])}])})};
            {core=Apply ({core=Internal ENABLED}, [
                {core=Quant (
                    Exists,
                    [(nm_a, Constant, Domain dom_a)],
                    {core=Apply (a, [{core=Ix 1}])})}
                ])}
            ]) when (
                (E_eq.expr dom_a dom_b) &&
                (E_eq.expr a b) &&
                ((E_levels.get_level dom_a) <= 1)
                )
            ->
                Internal TRUE

        (* ------------------------------------------------
        ENABLED distributes over disjunction

            ENABLED (a \/ b) <=> (ENABLED a \/ ENABLED b)
            ENABLED (a \/ b) <=> (ENABLED b \/ ENABLED a)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Disj}, [a; b])}]
                )};
            {core=Apply ({core=Internal Disj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])}
            ])
        (* (ENABLED a \/ ENABLED b) <=> ENABLED (a \/ b)
           (ENABLED b \/ ENABLED a) <=> ENABLED (a \/ b)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal Disj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])};
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Disj}, [a; b])}]
                )}
            ]) when (
                ((E_eq.expr a c) && (E_eq.expr b d)) ||
                ((E_eq.expr a d) && (E_eq.expr b c)) )
            ->
                let a_level = E_levels.get_level a in
                let b_level = E_levels.get_level b in
                assert (a_level <= 2);
                assert (b_level <= 2);
                Internal TRUE

        (* ------------------------------------------------
        ENABLED distributes over conjunction of actions
        with disjoint sets of primed variables

           ENABLED (a /\ b) <=> (ENABLED a /\ ENABLED b)
           ENABLED (a /\ b) <=> (ENABLED b /\ ENABLED a)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [a; b])}]
                )};
            {core=Apply ({core=Internal Conj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])}
            ])
        (* (ENABLED a /\ ENABLED b) <=> ENABLED (a /\ b)
           (ENABLED b /\ ENABLED a) <=> ENABLED (a /\ b)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal Conj}, [
                    {core=Apply ({core=Internal ENABLED}, [c])};
                    {core=Apply ({core=Internal ENABLED}, [d])}
                ])};
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [a; b])}]
                )}
            ]) when (
                ((E_eq.expr a c) && (E_eq.expr b d)) ||
                ((E_eq.expr a d) && (E_eq.expr b c)) )
            ->
                let a_variables = collect_primed_vars cx_goal a in
                let b_variables = collect_primed_vars cx_goal b in
                begin
                match (a_variables, b_variables) with
                | (Some a_variables, Some b_variables) ->
                    let cap = List.filter
                        (fun x -> List.mem x a_variables) b_variables in
                    let isempty = (List.length cap) = 0 in
                    (* assert actions *)
                    let a_level = E_levels.get_level a in
                    let b_level = E_levels.get_level b in
                    assert (a_level <= 2);
                    assert (b_level <= 2);
                    if isempty then
                        Internal TRUE
                    else
                        expr.core
                | _ -> expr.core
                end

        (* ------------------------------------------------
        State predicates can be pulled outside ENABLED

           ENABLED (a /\ b) <=> (a /\ ENABLED b)
           ENABLED (b /\ a) <=> (a /\ ENABLED b)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [c; d])}]
                )};
            {core=Apply ({core=Internal Conj}, [
                    a;
                    {core=Apply ({core=Internal ENABLED}, [b])}
                ])}
            ])
        (* (a /\ ENABLED b) <=> ENABLED (a /\ b)
           (a /\ ENABLED b) <=> ENABLED (b /\ a)
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal Conj}, [
                    a;
                    {core=Apply ({core=Internal ENABLED}, [b])}
                ])};
            {core=Apply ({core=Internal ENABLED},
                    [{core=Apply ({core=Internal Conj}, [c; d])}]
                )}
            ]) when (
                ((E_eq.expr a c) && (E_eq.expr b d)) ||
                ((E_eq.expr a d) && (E_eq.expr b c)) )
            ->
                let a_level = E_levels.get_level a in
                let b_level = E_levels.get_level b in
                if (a_level <= 1) && (b_level <= 2) then
                    Internal TRUE
                else
                    expr.core
        | _ -> expr.core
        in
        core @@ expr
        end in
    let sq = match expr.core with
        | Sequent sq -> sq
        | _ -> assert false in
    let (_, cx_goal) =
        let visitor = object (self: 'self)
            inherit [unit] E_visit.iter_visible_hyp
        end in
        visitor#hyps ((), cx) sq.context in
    let new_active = check_active cx_goal sq.active in
    let sq = {sq with active=new_active} in
    noprops (Sequent sq)

    (*
    begin if proved then
        Util.printf ~at:expr ~prefix:"[INFO]" "%s"
            ("\nProved " ^ rule ^ "\n")
    else
        failwith "ENABLEDaxioms proof directive did not succeed.\n" end;
    *)


let collect_top_conjuncts cx e =
    (* Return list of conjuncts. *)
    let conjuncts = ref Deque.empty in
    let visitor =
        object (self: 'self)
        inherit [unit] E_visit.iter as super

        method expr (((_), cx) as scx) e =
            match e.core with
            | Apply ({core=Internal Conj}, [a; b]) ->
                self#expr scx a;
                self#expr scx b
            | List (And, es) ->
                List.iter (self#expr scx) es
            | _ ->
                conjuncts := Deque.snoc !conjuncts e
    end
    in
    let scx = ((), cx) in
    visitor#expr scx e;
    Deque.to_list !conjuncts


let group_conjuncts cx conjuncts =
    (* compute the primed variables of each conjunct *)
    let primed_variables = List.map (collect_primed_vars cx) conjuncts in
    (* return single group if any set of primed variables is `None` *)
    let has_none = List.exists
        (fun x -> match x with
            | None -> true
            | _ -> false) primed_variables in
    if has_none then
        [conjuncts]
    else
    begin
    (* split into minimal classes with disjoint sets of primed variables *)
    let primed_variables = List.map
        (fun x -> match x with
            | None -> assert false
            | Some x -> StringSet.of_seq (Stdlib.List.to_seq x)) primed_variables in
    let vars_conjuncts = List.map2 (fun a b -> (a, [b]))
        primed_variables conjuncts in
        (* (StringSet, expr list) list *)
    let groups: (StringSet.t * (E_t.expr list)) list ref = ref [] in
    let f (vars, es) =
        let (other, intersecting) = List.partition
            (fun (a, b) -> StringSet.disjoint a vars) !groups in
        let f (vars_a, es_a) (vars_b, es_b) =
            (StringSet.union vars_a vars_b, List.append es_a es_b) in
        let merged = List.fold_left f (vars, es) intersecting in
        groups := merged :: other in
    List.iter f vars_conjuncts;
    List.map (fun (vars, es) -> es) !groups
    end


let is_state_level cx e =
    (* Whether `e` is a state predicate or a state function. A parameter of
    a `LAMBDA` has level 0, but it stands for any argument, also for an
    action. *)
    (E_levels.get_level e) <= 1 && not (has_free_unknown cx e)


class enabled_rewriter =
  object (self : 'self)
  inherit [unit] E_visit.map_visible_hyp as super

  method expr scx oe =
    let cx = snd scx in
    begin
    let core = match oe.core with

    (* ------------------------------------------------
    ENABLED commutes with existential quantification

        ENABLED (\E i \in S:  A(i)) --> \E i \in S:  ENABLED A(i)
    *)
    | Apply ({core=Internal ENABLED}, [
            {core=Quant (
                Exists,
                [(nm, Constant, Domain dom)],
                e)}]) when (is_state_level cx dom) ->
        (* recurse *)
        let dom = self#expr scx dom in
        let e =
            let h =
                let bound = Bounded (dom, Visible) in
                let h_ = Fresh (nm, Shape_expr, Constant, bound) in
                h_ @@ nm in
            let scx =
                let (s, cx) = scx in
                let cx = Deque.snoc cx h in
                (s, cx) in
            self#expr scx e in
        (* form result *)
        let enabled_a_core = Apply (noprops (Internal ENABLED), [e]) in
        let enabled_a = noprops enabled_a_core in
        let core = Quant (
            Exists,
            [(nm, Constant, Domain dom)],
            enabled_a) in
        core

    (* ------------------------------------------------
    ENABLED distributes over disjunction

        ENABLED (a \/ b) --> (ENABLED a) \/ (ENABLED B)
    *)
    | Apply ({core=Internal ENABLED},
            [{core=Apply ({core=Internal Disj}, [a; b])}]) ->
        let a_level = E_levels.get_level a in
        let b_level = E_levels.get_level b in
        assert (a_level <= 2);
        assert (b_level <= 2);
        (* recurse *)
        let a = self#expr scx a in
        let b = self#expr scx b in
        (* form result *)
        let enabled_a_core = Apply (noprops (Internal ENABLED), [a]) in
        let enabled_b_core = Apply (noprops (Internal ENABLED), [b]) in
        let enabled_a = noprops enabled_a_core in
        let enabled_b = noprops enabled_b_core in
        let core = Apply (noprops (Internal Disj), [enabled_a; enabled_b]) in
        core

    (* ------------------------------------------------

        ENABLED \/ a
                ...
                \/ b
        -->
        \/ ENABLED a
        ...
        \/ ENABLED b
    *)
    | Apply ({core=Internal ENABLED},
            [{core=List (Or, es)}]) ->
        (* recurse *)
        let es = List.map (self#expr scx) es in
        (* form result *)
        let enabled_disjuncts = List.map
            (fun e ->
                let enabled = Apply (noprops (Internal ENABLED), [e]) in
                let enabled = noprops enabled in
                enabled)
            es in
        let core = List (Or, enabled_disjuncts) in
        core

    (* ------------------------------------------------
    ENABLED distributes within the ternary conditional

        ENABLED (IF p THEN a ELSE b) --> IF p THEN ENABLED a ELSE ENABLED B
    *)
    | Apply ({core=Internal ENABLED},
            [{core=If (p, a, b)}]) when (is_state_level cx p) ->
        (* recurse *)
        let p = self#expr scx p in
        let a = self#expr scx a in
        let b = self#expr scx b in
        (* form result *)
        let enabled_a_core = Apply (noprops (Internal ENABLED), [a]) in
        let enabled_b_core = Apply (noprops (Internal ENABLED), [b]) in
        let enabled_a = noprops enabled_a_core in
        let enabled_b = noprops enabled_b_core in
        let core = If (p, enabled_a, enabled_b) in
        core

    (* ------------------------------------------------
    ENABLED distributes within the CASE conditional

        ENABLED (CASE
            p1 -> a1
            [] ...
            [] pk -> ak
            [ [] OTHER -> b ]) -->
        CASE
            p1 -> ENABLED a1
            [] ...
            [] pk -> ENABLED ak
            [ [] OTHER -> ENABLED b ]
    *)
    | Apply ({core=Internal ENABLED},
            [{core=Case (arms, other)}]) ->
        let constants = List.filter
            (fun (p, _) -> is_state_level cx p) arms in
        let all_constants = ((List.length constants) = (List.length arms)) in
        (* recurse *)
        (* resursion occurs after getting the expression levels,
        so that we do not have to recompute them here for the
        newly mapped expressions
        *)
        let arms = List.map
            (fun (p, a) ->
                (self#expr scx p, self#expr scx a))
            arms in
        let other = Option.map
            (fun x -> self#expr scx x) other in
        (* form result *)
        if all_constants then
            begin
            let new_arms = List.map
                (fun (p, a) ->
                    let enabled_a_core = Apply (
                        noprops (Internal ENABLED), [a]) in
                    let enabled_a = noprops enabled_a_core in
                    (p, enabled_a)) arms in
            let new_other = Option.map (fun x ->
                let enabled_other_core = Apply (
                    noprops (Internal ENABLED), [x]) in
                let enabled_other = noprops enabled_other_core in
                enabled_other) other in
            let core = Case (new_arms, new_other) in
            core
            end
        else
            Apply (noprops (Internal ENABLED), [noprops (Case (arms, other))])

    (* ------------------------------------------------
    ENABLED distributes over conjunction of actions
    with disjoint sets of primed variables

        ENABLED (a /\ ... /\ b) --> ENABLED a /\ ... /\ ENABLED b
            where a, ..., b have disjoint sets of primed variables
    *)
    | Apply ({core=Internal ENABLED},
        [({core=Apply ({core=Internal Conj}, es)} as expr)])
    | Apply ({core=Internal ENABLED},
        [({core=List (And, es)} as expr)]) ->
        let conjuncts = collect_top_conjuncts cx expr in
        (* recurse *)
        let conjuncts = List.map (self#expr scx) conjuncts in
        (* form result *)
        let groups: E_t.expr list list = group_conjuncts cx conjuncts in
        let enabled_conjuncts = List.map
            (fun es ->
                let conj = (if ((List.length es) > 1) then
                        List (And, es)
                    else
                        (List.hd es).core)
                    in
                let conj = noprops conj in
                let enabled = Apply (noprops (Internal ENABLED), [conj]) in
                let enabled = noprops enabled in
                enabled) groups in
        let core = (if ((List.length enabled_conjuncts) > 1) then
                List (And, enabled_conjuncts)
            else
                (List.hd enabled_conjuncts).core)
            in
        core

    (* ------------------------------------------------
    State predicates can be pulled outside ENABLED

       ENABLED a --> a
    *)
    | Apply ({core=Internal ENABLED}, [a])
            when (is_state_level cx a) ->
        (self#expr scx a).core

    (* ------------------------------------------------
    Assignments are satisfiable

       ENABLED (x' = t) --> TRUE
        when t is a constant or state function
    *)
    | Apply ({core=Internal ENABLED} as enabled_op,
        [{core=Apply ({core=Internal Eq} as eq_op,
            [{core=Apply ({core=Internal Prime},
                [{core=Ix n}])} as xp; t])}])
            when (is_state_level cx t) ->
        let hyp = T.get_val_from_id cx n in
        begin match hyp.core with
        | Flex _ -> Internal TRUE
        | _ ->
            let t = self#expr scx t in
            let eq = Apply (eq_op, [xp; t]) in
            Apply (enabled_op, [noprops eq])
        end

    (* ------------------------------------------------
    Satisfiability of set containment

        ENABLED (x' \in S) --> S # {}
    *)
    | Apply ({core=Internal ENABLED} as enabled_op,
        [{core=Apply ({core=Internal Mem} as mem_op,
            [{core=Apply ({core=Internal Prime},
                [{core=Ix n}])} as xp; t])}])
            when (is_state_level cx t) ->
        let hyp = T.get_val_from_id cx n in
        begin match hyp.core with
        | Flex _ -> Apply (noprops (Internal Neq), [
                t;
                noprops (SetEnum [])
            ])
        | _ ->
            let t = self#expr scx t in
            let mem = Apply (mem_op, [xp; t]) in
            Apply (enabled_op, [noprops mem])
        end

    | _ -> (super#expr scx oe).core
    in
    let expr = noprops core in
    let expr = E_levels.compute_level cx expr in
    expr
    end

end


let enabled_rewrites cx expr =
    let expr = E_levels.compute_level cx expr in
    let visitor = new enabled_rewriter in
    let scx = ((), cx) in
    let old_expr = ref expr in
    let new_expr = ref (visitor#expr scx !old_expr) in
    while (not (E_eq.expr !new_expr !old_expr)) do
        (*
        print_string (E_fmt.string_of_expr cx !old_expr);
        print_string (E_fmt.string_of_expr cx !new_expr);
        *)
        old_expr := !new_expr;
        new_expr := visitor#expr scx !old_expr
    done;
    !new_expr


(* The condition for `ENABLEDrules`
==========================================================================

The rules

    A => B  |-  ENABLED A => ENABLED B
    A <=> B  |-  ENABLED A <=> ENABLED B

are correct only if the premise holds of the current state and EVERY next
state: `ENABLED` quantifies over the next state. The premise is what the
rest of the proof shows from the context of the obligation, for the current
behavior. So the context must not say anything about the next state, which
is the case if every assumption of the context has at most level 1:

  Let the assumptions hold of a behavior `s`, let `t` be a state, and let
  `s'` be a behavior that starts with the first state of `s`, followed by
  `t`. An assumption of level at most 1 depends only on the first state of
  the behavior, so all assumptions hold of `s'`. By the invariant of
  `Expr.Provenance.derived`, all proved facts of the context hold of `s'`
  too. The context implies the premise, hence the premise holds of `s'`,
  that is of the first state of `s` and the next state `t`.

The argument is about all assumptions, whether the step uses them or not:
the proof of a usable fact can depend on a hidden assumption. It does not
depend on the structure of the proof or on the name of the pragma.

The declared operators have the same value in `s` and in `s'`. This is
no restriction: the obligation is valid if it holds for all their values,
and an assumption about the current value of a `NEW ACTION a` has level 2.
*)
let holds_for_every_next_state (sq: sequent): bool =
    match
        let e = noprops (Sequent sq) in
        let e = recompute_level Deque.empty e in
        begin match e.core with
        | Sequent sq ->
            List.for_all
                (fun (a: E_provenance.assumption) ->
                    level_of a.cx a.formula <= 1)
                (E_provenance.assumptions sq.context)
        | _ -> false
        end
    with
    | verdict -> verdict
    | exception Failure _ -> false


(* The verdict of `holds_for_every_next_state` for the obligation that
carries this property. It is computed for the obligation as it has been
generated, before the preparation for the provers, which does not maintain
the provenance of the facts. The absence of the property means refusal. *)
let enabledrules_allowed: bool pfuncs =
    Property.make "Expr.Action.enabledrules_allowed"


let enabled_rules cx expr =
    let expr = E_levels.compute_level cx expr in
    (* TODO: consider including equality (constructor `Eq`)
    in addition to equivalence
    *)
    let check_active cx_goal expr =
        begin
        let core = match expr.core with
        (* Proof rule
            A <=> B  |-  ENABLED A <=> ENABLED B
        *)
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ])
            ->
                Apply (noprops (Internal Equiv), [a; b])

        (* Proof rule
            A => B  |-  ENABLED A => ENABLED B
        *)
        | Apply ({core=Internal Implies}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ])
            ->
                Apply (noprops (Internal Implies), [a; b])

        | _ -> expr.core
        in
        core @@ expr
        end in
    let sq = match expr.core with
        | Sequent sq -> sq
        | _ -> assert false in
    let (_, cx_goal) =
        let visitor = object (self: 'self)
            inherit [unit] E_visit.iter_visible_hyp
        end in
        visitor#hyps ((), cx) sq.context in
    let new_active = check_active cx_goal sq.active in
    let sq = {sq with active=new_active} in
    noprops (Sequent sq)

let implication_to_enabled cx expr =
    let expr = E_levels.compute_level cx expr in
    let found = ref false in
    let found_a_type = ref false in
    let found_b_type = ref false in
    let check_context hyps a b rule =
        let a = Option.get a in
        let b = Option.get b in
        let visitor = object (self: 'self)
            inherit [unit] E_visit.iter_visible_hyp

            method hyp (((), cx2) as scx) h =
                let shift_n = (Deque.size hyps) - (Deque.size cx2) in
                let shift = E_subst.shift shift_n in
                begin match h.core with
                    | Fact (expr, Visible, _) ->
                        begin match expr.core with
                        | Apply ({core=Internal ENABLED}, [{core=
                                    Apply ({core=Internal Conj}, [p; q])
                                }]) when
                                    let p_ = E_subst.app_expr shift p in
                                    let q_ = E_subst.app_expr shift q in
                                    (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                    (rule = "pconj")
                                ->
                            found := true
                        | Apply ({core=Internal ENABLED}, [{core=
                                    Apply ({core=Internal Disj}, [p; q])
                                }]) when
                                    let p_ = E_subst.app_expr shift p in
                                    let q_ = E_subst.app_expr shift q in
                                    (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                    (rule = "abdisj")
                                ->
                            found := true
                        | Apply ({core=Internal Disj}, [
                                    {core=Apply ({core=Internal ENABLED}, [p])};
                                    {core=Apply ({core=Internal ENABLED}, [q])}
                                ]) when
                                    let p_ = E_subst.app_expr shift p in
                                    let q_ = E_subst.app_expr shift q in
                                    (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                    (rule = "abdisj_inverse")
                                ->
                            found := true
                        | Apply ({core=Internal ENABLED}, [{core=
                                    Apply ({core=Internal Conj}, [p; q])
                                }]) when
                                    let p_ = E_subst.app_expr shift p in
                                    let q_ = E_subst.app_expr shift q in
                                    (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                    (rule = "abconj")
                                ->
                            found := true
                        | Apply ({core=Internal Conj}, [
                                    {core=Apply ({core=Internal ENABLED}, [p])};
                                    {core=Apply ({core=Internal ENABLED}, [q])}
                                ]) when
                                    let p_ = E_subst.app_expr shift p in
                                    let q_ = E_subst.app_expr shift q in
                                    (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                    ((rule = "abconj_inverse") ||
                                     (rule = "pconj_inverse"))
                                ->
                            found := true
                        | Apply ({core=Internal Conj}, [p; {core=
                                Apply ({core=Internal ENABLED}, [q])}]) when
                                let p_ = E_subst.app_expr shift p in
                                let q_ = E_subst.app_expr shift q in
                                (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                (rule = "pconj_inverse") ->
                            found := true
                        | Apply ({core=Internal Equiv}, [p; q]) when
                                let p_ = E_subst.app_expr shift p in
                                let q_ = E_subst.app_expr shift q in
                                (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                (rule = "equiv") ->
                            found := true;
                            found_a_type := true;
                            found_b_type := true
                        | Apply ({core=Internal Eq}, [p; q]) when
                                let p_ = E_subst.app_expr shift p in
                                let q_ = E_subst.app_expr shift q in
                                (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                (rule = "equiv") ->
                            found := true
                        | Apply ({core=Internal Mem},
                                    [p; {core=Internal BOOLEAN}]) when
                                let p_ = E_subst.app_expr shift p in
                                (E_eq.expr p_ a) ->
                            found_a_type := true
                        | Apply ({core=Internal Mem},
                                    [q; {core=Internal BOOLEAN}]) when
                                let q_ = E_subst.app_expr shift q in
                                (E_eq.expr q_ b) ->
                            found_b_type := true
                        | Apply ({core=Internal Implies}, [p; q]) when
                                (*
                                print_string "\n";
                                print_string (E_fmt.string_of_expr cx2 expr);
                                print_string (E_fmt.string_of_expr cx2 p);
                                print_string (E_fmt.string_of_expr cx2 q);
                                *)
                                let p_ = E_subst.app_expr shift p in
                                let q_ = E_subst.app_expr shift q in
                                (E_eq.expr p_ a) && (E_eq.expr q_ b) &&
                                (rule = "implies") ->
                            found := true
                        | _ -> () end
                    | _ -> ()
                end;
                E_visit.adj scx h
        end in
        let (_, cx3) = visitor#hyps ((), cx) hyps in
        ignore cx3
        (*
        print_string (E_fmt.string_of_expr cx3 a);
        print_string (E_fmt.string_of_expr cx3 b);
        *)
        in
    let check_active cx_goal expr =
        match expr.core with
        | Apply ({core=Internal ENABLED}, [{core=
                    Apply ({core=Internal Disj}, [a; b])
                }]) ->
            let a_level = E_levels.get_level a in
            let b_level = E_levels.get_level b in
            assert (a_level <= 2);
            assert (b_level <= 2);
            (Some a, Some b, "abdisj_inverse")
        | Apply ({core=Internal Disj}, [
                    {core=Apply ({core=Internal ENABLED}, [a])};
                    {core=Apply ({core=Internal ENABLED}, [b])}
                ]) ->
            let a_level = E_levels.get_level a in
            let b_level = E_levels.get_level b in
            assert (a_level <= 2);
            assert (b_level <= 2);
            (Some a, Some b, "abdisj")
        | Apply ({core=Internal ENABLED}, [{core=
                    Apply ({core=Internal Conj}, [a; b])
                }]) ->
            let a_variables = E_visit.collect_primed_vars cx_goal a in
            let b_variables = E_visit.collect_primed_vars cx_goal b in
            let cap = List.filter
                        (fun x -> List.mem x a_variables) b_variables in
            let isempty = (List.length cap) = 0 in
            let a_level = E_levels.get_level a in
            let b_level = E_levels.get_level b in
            assert (a_level <= 2);
            assert (b_level <= 2);
            if isempty then
                begin
                if (a_level = 2) then
                    (Some a, Some b, "abconj_inverse")
                else
                    (Some a, Some b, "pconj_inverse")
                end
            else
                begin
                (None, None, " ")
                end
        | Apply ({core=Internal Conj}, [
                    {core=Apply ({core=Internal ENABLED}, [a])};
                    {core=Apply ({core=Internal ENABLED}, [b])}
                ]) ->
            let a_variables = E_visit.collect_primed_vars cx_goal a in
            let b_variables = E_visit.collect_primed_vars cx_goal b in
            let cap = List.filter
                        (fun x -> List.mem x a_variables) b_variables in
            let isempty = (List.length cap) = 0 in
            if isempty then
                begin
                (Some a, Some b, "abconj")
                end
            else
                begin
                (None, None, " ")
                end
        | Apply ({core=Internal Conj}, [p; {core=
                Apply ({core=Internal ENABLED}, [a])}]) ->
            let p_level = E_levels.get_level p in
            let a_level = E_levels.get_level a in
            if (p_level <= 1) && (a_level <= 2) then
                (Some p, Some a, "pconj")
            else
                (None, None, " ")
        | Apply ({core=Internal Equiv}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ]) -> (Some a, Some b, "equiv")
        | Apply ({core=Internal Implies}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ]) -> (Some a, Some b, "implies")
        | Apply ({core=Internal Eq}, [
            {core=Apply ({core=Internal ENABLED}, [a])};
            {core=Apply ({core=Internal ENABLED}, [b])}
            ]) -> (Some a, Some b, "equiv")
        | _ -> (None, None, " ")
        in
    match expr.core with
    | Sequent sq -> begin
        let hyps = sq.context in
        let active = sq.active in
        let visitor = object (self: 'self)
            inherit [unit] E_visit.iter_visible_hyp
        end in
        let (_, cx_goal) = visitor#hyps ((), cx) hyps in
        let (a, b, rule) = check_active cx_goal active in
        if a <> None then begin
            check_context hyps a b rule
        end;
        let proved = !found && !found_a_type && !found_b_type in
        begin if proved then
            Util.printf ~at:expr ~prefix:"[INFO]" "%s"
                ("\nProved " ^ rule ^ "\n")
        else
            failwith "ENABLEDaxioms proof directive did not succeed.\n" end;
        let core = (if proved then Internal TRUE else expr.core) in
        let active = noprops core in
        let sq = {sq with active=active} in
        noprops (Sequent sq)
        end
    | _ -> assert false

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
    let e = expand_definitions ~instantiation cx e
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


let quantify
        (cx: T.ctx)
        (e: expr)
        ~(expand_enabled: bool)
        ~(expand_cdot: bool):
            expr =
    let visitor = new replace_action_operators_with_quantifiers in
    visitor#replace cx e
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot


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
    let e_ = expand_definitions cx e_
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot
        ~autouse:autouse in
    (* replace `ENABLED` and `\cdot` with `\E` *)
    (*
    let visitor = new expansion_of_action_operators in
    visitor#expand cx e_
        ~expand_enabled:expand_enabled
        ~expand_cdot:expand_cdot
    *)
    let visitor = new lambdify_action_operators in
    (* Not lambdifying an operator is expected to raise the same errors that
    not passing `expand_operator` does for the class
    `expansion_of_action_operators`.
    *)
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
