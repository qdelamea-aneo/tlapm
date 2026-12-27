(*
 * module/m_elab.ml --- elaborating modules
 *
 *
 * Copyright (C) 2008-2010  INRIA and Microsoft Corporation
 *)
open Ext
open Property
open Util

open Expr.T
open Expr.Subst
open Proof.T

open M_t




(******************************************************************************)


(* The theorem `sq` under the additional assumption `e`: what is known of the
theorem of an instantiated module with the assumption `e`.  Both are in the
same context.  With `nparams` > 0 parameters of the instance, the assumption
is a `LAMBDA`, see `localize`.  The theorem is a `LAMBDA` if this instance or
one within the instantiated module has parameters; those of this instance come
first, and the assumption is the one for the same arguments. *)
let assume ~at nparams e sq =
  let cons e sq =
    let sq = app_sequent (shift 1) sq in
    let h = Fact (e, Visible, Always) @@ at in
    { sq with context = Deque.cons h sq.context }
  in
  match sq.active.core with
  | Lambda (vs, body) when Deque.null sq.context ->
      let n = List.length vs in
      let params = List.init nparams (fun k -> Ix (n - k) @@ at) in
      let e = normalize (app_expr (shift n) e) params @@ at in
      let sq' = match body.core with
        | Sequent sq' -> sq'
        | _ -> { context = Deque.empty ; active = body }
      in
      { sq with active =
          Lambda (vs, Sequent (cons e sq') @@ body) @@ sq.active }
  | _ ->
      assert (nparams = 0) ;
      cons e sq


(* The name of the assumption `mu`, with the statement `e`. *)
let assumption_name mu nm e =
  let ex = if has mu M_scope.local_prop then Local else Export in
  Definition (Operator (nm, e) @@ mu, Proof Always, Visible, ex) @@ mu


(* The assumptions of an instantiated module are not assumptions of the
module that contains the instance: each becomes an assumption of the theorems
that follow it.  [holds units e] says that `e`, which is in the context of the
instance and of the units before it, the last one first, is an assumption of
this module too: the theorems need not assume it. *)
let localize_axioms ~holds nparams body =
  let rec spin prefix = function
    | [] -> List.rev prefix
    | mu :: mus ->
        begin match mu.core with
        | Axiom (nm, e) ->
            let assumed = nparams > 0 || not (holds prefix e) in
            let (prefix, e) =
                (* [NOTE] e is shifted by 1 and moved into mus, then
                 * mus is shifted by -1 before spinning *)
              match nm with
              | None ->
                  (prefix, app_expr (shift 1) e)
              | Some nm -> (assumption_name mu nm e :: prefix, Ix 2 @@ mu)
            in
            let rec insert_ax rinits n = function
              | [] -> List.rev rinits
              | mu :: mus ->
                  begin match mu.core with
                  | Theorem (nm, sq, naxs, prf,prf_orig, summ) when assumed ->
                      let sq = assume ~at:mu nparams (app_expr (shift n) e) sq in
                      let naxs = naxs + 1 in
                      let mu =
                        Theorem (nm, sq, naxs, prf, prf_orig, summ) @@ mu
                      in
                      insert_ax (mu :: rinits)
                                (if nm = None then n + 1 else n + 2)
                                mus
                  | _ ->
                      insert_ax (mu :: rinits) (n + hyp_size mu) mus
                end
            in
            let mus = insert_ax [] 0 mus in
            let (_, mus) = M_subst.app_modunits (shift (-1)) mus in
            spin prefix mus
        | _ ->
            spin (mu :: prefix) mus
        end
  in
  spin [] body

(******************************************************************************)

let salt_counter = ref 0
let salt oname =
  incr salt_counter;
  (oname.core ^ "$" ^ string_of_int !salt_counter) @@ oname


module StringMap = Util.Coll.Sm  (* Map.Make(String) *)
module StringSet = Util.Coll.Ss  (* Set.Make(String) *)

open Util

module HintMap = Util.Coll.Hm
module HintSet = Util.Coll.Hs
module IntSet = Util.Coll.Is
module IntMap = Util.Coll.Im


let module_parameters (tla_module: M_t.mule):
        StringSet.t =
    (* Return a `StringSet` containing the `VARIABLE` and `CONSTANT`
    identifiers declared in module scope in the module `tla_module`.
    *)
    let rec scan params = function
        | [] -> params
        | module_unit :: module_units ->
            let params = begin match module_unit.core with
                | Constants constants ->
                    let f = fun params (name, _) ->
                                StringSet.add name.core params in
                    List.fold_left f params constants
                | Variables variables ->
                    let f = fun params name ->
                                StringSet.add name.core params in
                    List.fold_left f params variables
                | _ -> params
            end in
            scan params module_units in
      scan StringSet.empty tla_module.core.body


(* The names that are visible in the unit that is elaborated, see `M_scope`. *)
type scope = {
  find_module : string -> M_t.mule option;
  find_name : Expr.T.ctx -> string -> (int * Expr.T.hyp) option;
  find_unit : M_scope.id -> int option;
    (* the position in the context of the unit with this identity *)
  assumptions : (M_scope.id * int) list;
    (* the assumptions in the context, each with the position of its fact *)
}


(* Whether two expressions in the context `cx` are equal up to the names of
definitions: a definition of a module and its copy by an instance that changes
nothing in it are equal.  If they are equal, the result contains the
definitions to expand to see it. *)
let same_meaning cx e f =
    let expanded = ref IntSet.empty in
    let body n =
        match Deque.nth ~backwards:true cx (n - 1) with
        | Some {core = Defn ({core = Operator (_, e)}, _, _, _)} ->
            Some (app_expr (shift n) e)
        | _ -> None in
    let rec expand e =
        match e.core with
        | Ix n ->
            begin match body n with
            | Some op ->
                expanded := IntSet.add n !expanded ;
                expand op
            | None -> e
            end
        | Apply ({core = Ix n}, args) ->
            begin match body n with
            | Some ({core = Lambda (vs, _)} as op)
              when List.length vs = List.length args ->
                expanded := IntSet.add n !expanded ;
                expand (normalize op args @@ e)
            | _ -> e
            end
        | _ -> e in
    let known = Hashtbl.create 16 in
    let rec same e f =
        let e = expand e in
        let f = expand f in
        match e.core, f.core with
        | Ix i, Ix j -> i = j
        | _ ->
            Expr.Eq.expr_with (fun ~depth i j ->
                i = j || same_names (i - depth, j - depth)) e f
    and same_names (i, j) =
        Hashtbl.mem known (i, j)
        || same (noprops (Ix i)) (noprops (Ix j))
            && (Hashtbl.add known (i, j) () ; true) in
    if same e f then Some (IntSet.elements !expanded) else None


(* The assumption of the module that says the same as `e`, which is in the
context `cx`: as a proof can cite it, and the definitions to expand to see that
it is the same. *)
let known_assumption (scope: scope) cx e =
    Stdlib.List.find_map (fun (_, position) ->
        match Deque.nth cx position with
        | Some {core = Fact (f, _, _)} ->
            let f = app_expr (shift (Deque.size cx - position)) f in
            Option.map (fun defs -> (f, defs)) (same_meaning cx e f)
        | _ -> None) scope.assumptions


(* What `BY us` uses: `us`, and the assumptions of the module among the
hypotheses of the theorems that `us` cites.  A theorem of an instance has the
assumptions of the instantiated module as hypotheses, except those that were
known where the instance is written.  A module that extends that module can
know more of them. *)
let with_known_hypotheses scope cx (us : usable) =
    let rec hypotheses sq =
        match Deque.front sq.context with
        | Some ({core = Fact (e, _, _)}, context) ->
            e :: hypotheses (app_sequent (shift (-1)) { sq with context })
        | _ -> [] in
    let of_theorem n args =
        match Deque.nth ~backwards:true cx (n - 2) with
        | Some {core = Fact (e, _, _)} ->
            let e = app_expr (shift (n - 1)) e in
            let e = match e.core with
                | Lambda (vs, _) when List.length vs = List.length args ->
                    normalize e args
                | _ -> e.core in
            begin match e with
            | Sequent sq -> hypotheses sq
            | _ -> []
            end
        | _ -> [] in
    let of_fact fact =
        match fact.core with
        | Ix n when n > 1 -> of_theorem n []
        | Apply ({core = Ix n}, args) when n > 1 -> of_theorem n args
        | _ -> [] in
    List.fold_left (fun (us : usable) e ->
        match known_assumption scope cx e with
        | Some (f, defs) ->
            { facts = if List.exists (Expr.Eq.expr f) us.facts then us.facts
                else us.facts @ [f] ;
              defs = us.defs @ List.map (fun n -> Dx n @@ e) defs }
        | None -> us) us (Stdlib.List.concat_map of_fact us.facts)


let find_instantiated_module
        (instance: Expr.T.instance wrapped)
        (scope: scope):
            M_t.mule =
    let module_name = instance.core.inst_mod in
    match scope.find_module module_name with
    | Some tla_module -> tla_module
    | None ->
        Errors.err ~at:instance
            "Module %S not found"
            module_name;
        failwith "Module.Elab.is_instance_of_module"


let instance_substitution_to_map
        (instance: Expr.T.instance wrapped) =
    (* Roll given substitution into a map for efficient lookup *)
    let (instance_substitution: (hint * Expr.T.expr) list) =
        instance.core.inst_sub in
    let f = fun subst (var, expr) -> HintMap.add var expr subst in
    let substitution_map =
        List.fold_left f HintMap.empty instance_substitution in
    substitution_map


let assert_instance_substitutes_declared_identifiers
        substitution_map
        module_parameters
        (module_name: string):
            unit =
    (* Raise error if any instantiated parameter is not declared in the
    instantiated module.
    *)
    let check (op: hint) _ =
        if not (StringSet.mem op.core module_parameters) then begin
            Errors.err ~at:op "%s" (
                "Parameter " ^ op.core ^ " occurs in the statement " ^
                "`INSTANCE " ^ module_name ^ " WITH`, " ^
                "and is not declared in the module " ^ module_name ^ "\n");
            failwith "Module.Elab.instance_substitutes_declared_identifiers"
        end
        in
    HintMap.iter check substitution_map


(* If the instantiated module extends two modules that declare a name, then it
has two declarations, and its text can only name the first one. *)
let assert_parameters_are_visible
        (instance: Expr.T.instance wrapped) (tla_module: M_t.mule) =
    List.iter (fun mu -> match mu.core with
        | Constants ((nm, _) :: _) | Variables (nm :: _)
          when has mu M_scope.local_prop ->
            Errors.err ~at:instance
                "The module %s extends two modules that declare %s.  These \
                 are two declarations, and an instance would replace only \
                 one of them.  This is not supported: declare %s in a module \
                 that both extend."
                instance.core.inst_mod nm.core nm.core ;
            failwith "Module.Elab.assert_parameters_are_visible"
        | _ -> ()) tla_module.core.body


(* The substitution that moves an expression from a context of size `from` to
one of size `into`.  `target p` is the new position of the hypothesis at the
position `p`; it is `p` below `lowest`. *)
let moving ~lowest ~from ~into target =
    let lowest = min lowest from in
    List.fold_right scons
        (List.init (from - lowest) (fun k ->
            noprops (Ix (into - target (from - k - 1)))))
        (shift (into - lowest))


(* The substitution `sub` after `n` hypotheses to which nothing refers. *)
let dropped n sub =
    List.fold_left (fun sub _ -> scons (noprops (Ix 0)) sub)
        sub (List.init n Fun.id)


(* The body of the instantiated module in the context `cx` of the instance,
whose substitution is `subst`.

A submodule can have declarations in common with its context, because an
enclosing module extends the module that declares them too.  In the body of
the module as others see it (`M_scope.closed_prop`) they are declared once
more.  In the result each of them is declared once, before `ENABLED` and
`\cdot` are rewritten and before any expression replaces it:

- If the instance keeps the declaration, it is the one of the context.  What
  the context says about it holds.

- If the instance replaces it, it is a declaration of the module.  The
  submodule can use definitions of the context that depend on it.  A
  definition stands for its expansion, so the instance applies to these
  definitions too: the module gets its own copies.  The assumptions of the
  context that depend on the declaration can be used in the proofs of the
  submodule.  They become assumptions of the module, so that the theorems of
  the instance assume them for the new expression. *)
let instantiated_body
        (instance: Expr.T.instance wrapped)
        (scope: scope) cx (tla_module: M_t.mule) subst =
    let depth = tla_module.core.defdepth in
    let size = Deque.size cx in
    assert (depth <= size) ;
    let body = tla_module.core.body in
    let shared mu =
        match Stdlib.Option.bind (query mu M_scope.unit_prop)
            scope.find_unit with
        | Some position when position < depth -> Some position
        | _ -> None in
    let replaced = List.filter_map (fun mu -> match mu.core, shared mu with
        | (Constants [nm, _] | Variables [nm]), Some position ->
            begin match (HintMap.find nm subst).core with
            | Ix n when size - n = position -> None
            | _ -> Some (position, mu)
            end
        | _ -> None) body in
    (* the positions of the context `scx` to which the hypotheses refer,
    without the bound identifiers *)
    let references scx hyps =
        let outside = Deque.size (snd scx) in
        let found = ref IntSet.empty in
        let visitor = object
            inherit [unit] Expr.Visit.iter as super
            method expr scx e =
                match e.core with
                | Ix n ->
                    let position = Deque.size (snd scx) - n in
                    if position < outside then
                        found := IntSet.add position !found
                | _ -> super#expr scx e
        end in
        let scx = List.fold_left visitor#hyp scx hyps in
        (scx, !found) in
    let depends = Array.make depth false in
    let refers = Array.make depth IntSet.empty in
    let context = Deque.first_n cx depth in
    if replaced <> [] then
        ignore (Deque.fold_left (fun scx hyp ->
            let position = Deque.size (snd scx) in
            let (scx, found) = references scx [hyp] in
            refers.(position) <- found ;
            depends.(position) <- List.mem_assoc position replaced
                || IntSet.exists (Array.get depends) found ;
            scx) ((), Deque.empty) context) ;
    let assumptions = List.filter_map (fun (id, position) ->
        if position < depth && depends.(position)
            && List.mem id (get tla_module M_scope.assumptions_prop)
            && not (List.exists (fun mu -> match mu.core with
                | Axiom _ -> query mu M_scope.unit_prop = Some id
                | _ -> false) body)
        then Some position else None) scope.assumptions in
    if assumptions <> [] then
        Errors.warn ~at:instance
            "The instance replaces a declaration that the module %s has in \
             common with the module that contains it.  The theorems of the \
             instance assume what the assumptions of this module say about \
             it."
            instance.core.inst_mod ;
    (* what the module needs of the context, and depends on what is replaced *)
    let needed =
        let rec add position needed =
            if position >= depth || not depends.(position)
                || IntSet.mem position needed then needed
            else IntSet.fold add refers.(position)
                (IntSet.add position needed) in
        let used = if replaced = [] then IntSet.empty
            else snd (references ((), context)
                (Stdlib.List.concat_map hyps_of_modunit body)) in
        IntSet.fold add used (List.fold_right add assumptions IntSet.empty) in
    (* The declarations come first, because the order of the units need not be
    the one of the context. *)
    let copied = replaced @ List.filter_map (fun position ->
        if List.mem_assoc position replaced then None
        else
            let hyp = Option.get (Deque.nth cx position) in
            let mu = match hyp.core with
                | Defn (df, _, _, _) -> Definition (df, Builtin, Visible, Local)
                | Fact (e, _, _) -> Axiom (None, e)
                | _ -> Errors.bug ~at:hyp "Module.Elab.instantiated_body" in
            Some (position, mu @@ hyp)) (IntSet.elements needed) in
    let target =
        let places = Hashtbl.create 16 in
        List.iteri (fun k (position, _) ->
            Hashtbl.replace places position (size + k)) copied ;
        fun position ->
            Option.default position (Hashtbl.find_opt places position) in
    let moving = moving
        ~lowest:(List.fold_left (fun p (q, _) -> min p q) depth copied) in
    let copies = List.mapi (fun k (from, mu) ->
        snd (M_subst.app_modunit (moving ~from ~into:(size + k) target) mu))
        copied in
    let rec units sub into = function
        | [] -> []
        | mu :: mus ->
            match mu.core, shared mu with
            | (Constants _ | Variables _), Some position ->
                units (scons (Ix (into - target position) @@ mu) sub) into mus
            | Axiom (nm, e), Some position
              when not depends.(position + hyp_size mu - 1) ->
                (* an assumption of the context *)
                begin match nm with
                | None -> units (dropped 1 sub) into mus
                | Some nm ->
                    assumption_name mu nm (app_expr sub e)
                        :: units (dropped 1 (bump sub)) (into + 1) mus
                end
            | _ ->
                let (sub, mu) = M_subst.app_modunit sub mu in
                mu :: units sub (into + hyp_size mu) mus
    in
    let into = size + List.length copies in
    copies @ units (moving ~from:depth ~into target) into body


let extend_context
        (cx: Expr.T.ctx)
        (instance_args: hints):
            Expr.T.ctx =
    (* Extend the context `cx` with the parameters that occur in the
    `WITH` of the statement `INSTANCE ModuleName WITH ...`.

    The parameters are declared as `CONSTANTS` of arity _ ,
    in module scope.
    *)
    let extend cx v =
        let fresh_op = Fresh (v, Shape_expr, Unknown, Unbounded) in
        let decl = fresh_op @@ v in
        Deque.snoc cx decl  (* append to module context *)
    in
    List.fold_left extend cx instance_args


let complete_with_statement_params
        inst
        substitution_map
        (module_parameters: StringSet.t)
        find_name
            =
    (* Complete the substitution with the missing parameters *)
    let f s subst =
        if HintMap.mem (s @@ inst) subst then
            subst
        else
            match find_name s with
            | None ->
                Errors.err ~at:inst "%s" (
                    "Required parameter " ^ s ^ " for module " ^
                    inst.core.inst_mod ^ " could not be inferred.\n");
                failwith "Module.Elab.complete_with_statement_params"
            | Some _ ->
            HintMap.add (s @@ inst) (Opaque s @@ inst) subst
    in
    StringSet.fold f module_parameters substitution_map


let anonymize_substitution anon cx subst =
    HintMap.map (anon#expr ([], cx)) subst


let is_constant_module cx body =
    (* Whether the module with the given `body` is a constant module
    (Specifying Systems, Section 17.8): it declares no variables, and all its
    definitions and theorems are constant.  Proofs do not matter, because
    they are not instantiated. *)
    let level = Expr.Levels.get_level in
    let compute = Expr.Levels.compute_level in
    let rec spin cx = function
        | [] -> true
        | mu :: mus ->
            (* The definitions enter the context with their level, so that it
            is not computed again at each occurrence. *)
            let (constant, hyps) = match mu.core with
                | Variables _ -> (false, [])
                | Definition ({core = Operator (nm, e)} as df, wd, vis, ex) ->
                    let e = compute cx e in
                    let df = Operator (nm, e) @@ df in
                    (level e = 0, [Defn (df, wd, vis, ex) @@ mu])
                | Definition ({core = Bpragma (_, e, _)}, _, _, _)
                | Axiom (_, e) ->
                    (level (compute cx e) = 0, hyps_of_modunit mu)
                | Theorem (_, sq, _, _, _, _) ->
                    let e = exprify_sequent sq @@ mu in
                    (level (compute cx e) = 0, hyps_of_modunit mu)
                | Constants _ | Recursives _ -> (true, hyps_of_modunit mu)
                (* not instantiated, like proofs *)
                | Submod _ | Mutate _ -> (true, hyps_of_modunit mu)
                (* do not occur in the body of a module that has been
                normalized *)
                | Definition ({core = Recursive _ | Instance _}, _, _, _)
                | Anoninst _ -> (false, []) in
            constant && spin (Deque.append_list cx hyps) mus
    in
    spin cx body


let level_name = function
    | 0 -> "constant"
    | 1 -> "state function"
    | 2 -> "action"
    | _ -> "temporal formula"


let check_substitution_levels
        (inst: Expr.T.instance wrapped)
        cx body subst =
    (* Raise an error if the substitution `subst`, in the context `cx`, is not
    allowed for the module `inst.core.inst_mod` with the given `body`.

    A theorem of a constant module holds for all values of its parameters, so
    any expression can replace a constant.  A theorem of another module can
    depend on the level of the parameters, for example `c' = c` for a
    constant `c`.  Then a constant can be replaced only by a constant, and a
    variable only by a state function.

    In both cases an operator must be Leibniz.  Otherwise its instances for
    all constants do not determine its instance for a state function. *)
    let module_name = inst.core.inst_mod in
    let constant_module = lazy (is_constant_module cx body) in
    let check nm shp max_level =
        let e = HintMap.find nm subst in
        let level = Expr.Levels.get_level (Expr.Levels.compute_level cx e) in
        if level > max_level && not (Lazy.force constant_module) then begin
            Errors.err ~at:e
                "Level error in instantiating module '%s': \
                 the level of the expression or operator substituted for \
                 '%s' is %d (%s), but it must be at most %d (%s), because \
                 '%s' is not a constant module."
                module_name nm.core
                level (level_name level)
                max_level (level_name max_level)
                module_name ;
            failwith "Module.Elab.check_substitution_levels"
        end ;
        match shp with
        | Shape_op _ when not (Expr.SubstOp.is_leibniz cx e) ->
            Errors.err ~at:e
                "Error in instantiating module '%s': \
                 A non-Leibniz operator substituted for '%s'."
                module_name nm.core ;
            failwith "Module.Elab.check_substitution_levels"
        | _ -> ()
    in
    List.iter (fun mu -> match mu.core with
        | Constants cs -> List.iter (fun (nm, shp) -> check nm shp 0) cs
        | Variables vs -> List.iter (fun nm -> check nm Shape_expr 1) vs
        | _ -> ()) body


(* The highest level that the arguments of the instance `inst` with parameters
can have so that `check_substitution_levels` allows the substitution, for each
parameter.  The instance `I(a) == INSTANCE M WITH c <- a` exists for an
argument of any level, see `instantiate`, but the theorems of M hold only for
these arguments. *)
let argument_levels
        (inst: Expr.T.instance wrapped)
        cx body subst =
    let niargs = List.length inst.core.inst_args in
    let first = Deque.size cx - niargs in
    let allowed position kind =
        let cx = Deque.alter cx position (fun h -> match h.core with
            | Fresh (nm, shp, _, dom) -> Fresh (nm, shp, kind, dom) @@ h
            | _ -> Errors.bug ~at:inst "Module.Elab.argument_levels") in
        let at_most max_level nm =
            let e = HintMap.find nm subst in
            match Expr.Levels.recompute_level cx e with
            | e -> Expr.Levels.get_level e <= max_level
            | exception Failure _ -> false in
        List.for_all (fun mu -> match mu.core with
            | Constants cs -> List.for_all (fun (nm, _) -> at_most 0 nm) cs
            | Variables vs -> List.for_all (at_most 1) vs
            | _ -> true) body in
    if niargs = 0 then []
    else if is_constant_module cx body then List.init niargs (fun _ -> 3)
    else List.init niargs (fun k ->
        if allowed (first + k) Temporal then 3
        else if allowed (first + k) Action then 2
        else if allowed (first + k) State then 1
        else 0)


let remove_pf mu =
    (* Erase proofs from module `mu`. *)
    match mu.core with
    | Theorem (nm, sq, naxs, prf, prf_orig, summ) ->
        Theorem (nm, sq, naxs, (Omitted Implicit @@ prf), prf_orig, summ) @@ mu
    | _ -> mu


let lambdify_expr cx expr =
    (* Both `ENABLED` and `\cdot` need to be lambdified for
    soundly performing module instantiation.
    So pass `true` for those options.
    *)
    let lambdify_enabled = true in
    let lambdify_cdot = true in
    let autouse = true in
    let used_identifiers = Expr.Visit.collect_identifiers
        cx expr in
    let expr = Expr.Action.lambdify ~instantiation:true cx expr
            ~lambdify_enabled:lambdify_enabled
            ~lambdify_cdot:lambdify_cdot
            ~autouse:autouse
            ~used_identifiers:used_identifiers in
        expr


let lambdify_definition cx df =
    let expr = match df.core with
        | Operator (_, expr) -> expr
        | Bpragma (_, expr, _) -> expr
        | _ -> assert false in
    let expr = match expr.core with
        | Lambda _  (* arity < _, ... > *)
        | _ ->  (* arity _ *)
            let expr = lambdify_expr cx expr in
            Expr.Levels.rm_expr_level cx expr
        in
    let core = match df.core with
        | Operator (name, _) -> Operator (name, expr)
        | Bpragma (name, _, backend_args) -> Bpragma (name, expr, backend_args)
        | _ -> assert false in
    let df = core @@ df in
    Expr.Levels.rm_level df


let get_sequent expr = match expr.core with
    | Sequent sq -> sq
    | _ -> assert false


let lambdify_sequent cx (sq: Expr.T.sequent) =
    let sq_expr = noprops (Sequent sq) in
    let expr = lambdify_expr cx sq_expr in
    let expr = Expr.Levels.rm_expr_level cx expr in
    get_sequent expr


let lambdify_enabled_cdot cx mus =
    (* Lambdify `ENABLED` and `\cdot` in theorems and definitions. *)
    let visitor = object (self: 'self)
        inherit M_visit.map as super

        (* The context keeps the units as they are written, not their
        lambdified forms: a definition that a later unit has to expand
        within `ENABLED` or `\cdot` (or because it is applied to an
        argument that mentions variables, see
        `Expr.Expand_defs`) must be expanded to its
        original body. In the lambdified body the primed variables of
        the module are constants already, and nothing relates them to
        the variables of the unit that is being rewritten. *)
        method definition cx df wd visibility e =
            let lambdified = lambdify_definition cx df in
            let (cx, _) = super#definition cx df wd visibility e in
            (cx, Definition (lambdified, wd, visibility, e))

        method theorem cx name sq naxs prf prf_orig summ =
            (* Lambdify `ENABLED` and `\cdot` to ensure
            soundness of instantiation, and of wrapping within
            defined operators.
            *)
            let original = sq in
            let sq = begin
                try
                    lambdify_sequent cx sq
                with Failure msg ->
                    let msg = (msg ^
                        "\nCould not instantiate the theorem " ^ (
                        match name with
                        | Some s ->
                            "named: " ^ s.core ^ ", "
                        | None -> ""
                        ) ^ "at: " ^ (Expr.T.format_locus sq.active)) in
                    Util.printf ~at:sq.active ~prefix:"[ERROR]" "%s" msg;
                    Backend.Toolbox.print_message msg;
                    {context=Deque.empty; active=(Internal TRUE) @@ sq.active}
                end in
            (* Proofs are not instantiated, so mappings relevant to
            `ENABLED` and `\cdot` are not applied within proofs.
            *)
            let (cx, _) =
                super#theorem cx name original naxs prf prf_orig summ in
            (cx, Theorem (name, sq, naxs, prf, prf_orig, summ))
    end
    in
    let (cx, mus) = visitor#module_units cx mus in
    mus


let rec apply_subst body body_len subst = function
    (* Perform the substitution. *)
    | [] -> List.rev body
    | mu :: mus -> begin match mu.core with
        | Constants [nm, _]
        | Variables [nm] ->
            let e = HintMap.find nm subst in
            let e = app_expr (shift body_len) e in
            let (_, mus) = M_subst.app_modunits (scons e (shift 0)) mus in
            apply_subst body body_len subst mus
        | Constants (c :: cs) ->
            apply_subst body body_len subst (
                (Constants [c] @@ mu)
                    :: (Constants cs @@ mu)
                    :: mus)
        | Variables (v :: vs) ->
            apply_subst body body_len subst (
                (Variables [v] @@ mu)
                    :: (Variables vs @@ mu)
                    :: mus)
        | _ ->
            apply_subst (mu :: body) (body_len + hyp_size mu) subst mus
        end


let tweak iname nm =
    (* Name tweaking. *)
    match iname.core with
    | "" -> nm
    | _ -> (iname.core ^ "!" ^ nm.core) @@ nm


let resub_for n niargs iargs inst =
    (* Tweaking substitution. *)
    (* This function is inefficient because it builds intermediate lists
     * and then iterates over them. It has a conceptual simplicity,
     * but if/when performance becomes an issue, this should be revisited.
     * Performance will degrade linearly with the product of the number
     * of INSTANCEs and the (maximum) size of the instancees
     *
     * This function builds a substitution to be applied to the nth unit
     * occurring in the body of the instancee.
     *
     * Step 1. all non-params (indexes outside 1 .. n + niargs) are unchanged
     *)
    let sub = shift (n + niargs) in
    (* Step 2. instance parameters, which were bound before in cx, are changed
     *         to be bound locally in the defn. Thus, the tail of the subst
     *         (indexes in range n + 1 .. n + niargs) are moved to 1 .. niargs.
     *)
    let sub =
        List.fold_right
            scons
            (List.init niargs (fun k -> Ix (k + 1) @@ inst))
            sub
        in
    (* Step 3. original parameters are now shifted up by niargs to account
     *         for the now localized instance parameters.
     *)
    let sub =
        let l =
            let init k =
                let op = Ix (k + niargs + 1) @@ inst in
                (if (List.length iargs) >= 1 then begin
                    assert ((List.length iargs) >= 1);
                    Apply (op, iargs) @@ inst end
                else begin
                    assert ((List.length iargs) = 0);
                    op end)
                in
            List.init n init
        in
        List.fold_right scons l sub
    in
    sub


let lambdify e inst niargs =
    (* Add additional lambdas if needed. *)
    Expr.Levels.rm_level begin match e.core with
    | Lambda (vs, le) ->
        let ivs = List.map
                    (fun v -> (v, Shape_expr))
                    inst.core.inst_args in
        Lambda (ivs @ vs, le) @@ e
    | _ ->
        if niargs = 0 then
            e
        else begin
            let ivs = List.map
                        (fun v -> (v, Shape_expr))
                        inst.core.inst_args in
            Lambda (ivs, e) @@ e
        end
    end


(* `levels` are the `argument_levels` of the instance. *)
let rec localize body body_len iname niargs iargs levels inst local =
    (* An assumption or a theorem of a LOCAL instance within the instantiated
    module is not visible here, like a LOCAL definition. *)
    let unit_name mu nm = if has mu M_scope.local_prop then salt nm else nm in
    let localized mu =
      if local = Local then assign mu M_scope.local_prop () else mu in
    function
    (* For each definition and fact, resub and lambdify. *)
  | [] -> List.rev body
  | mu :: mus ->
      begin match mu.core with
      | Definition ({core = Operator (nm, e)} as df, wd, vis, ex) ->
          let nm = if ex = Local then salt nm else nm in
          let nm = tweak iname nm in
          let e = app_expr (resub_for body_len niargs iargs inst) e in
          let e = lambdify e inst niargs in
          let (wd, vis) =
            if ex = Local then (Builtin, Visible) else (wd, vis) in
          let ex = if ex = Local then Local else local in
          let mu = Definition (Operator (nm, e) @@ df, wd, vis, ex) @@ mu in
          localize (mu :: body) (body_len + 1) iname niargs iargs
            levels inst local mus
      | Definition ({core = Bpragma (nm, e, meth)} as df, wd, vis, ex) ->
          (* This case is almost excaclty a duplicate of the previous one *)
          let nm = if ex = Local then salt nm else nm in
          let nm = tweak iname nm in
          let e = app_expr (resub_for body_len niargs iargs inst) e in
          let e = lambdify e inst niargs in
          let (wd, vis) =
            if ex = Local then (Builtin, Visible) else (wd, vis) in
          let ex = if ex = Local then Local else local in
          let mu =
            Definition (Bpragma (nm, e, meth) @@ df, wd, vis, ex) @@ mu
          in
          localize (mu :: body) (body_len + 1) iname niargs iargs
            levels inst local mus
      | Axiom (nm, e) ->
          let nm = Option.map (fun nm -> tweak iname (unit_name mu nm)) nm in
          let e = app_expr (resub_for body_len niargs iargs inst) e in
          let e = lambdify e inst niargs in
          let mu = localized (Axiom (nm, e) @@ mu) in
          localize (mu :: body) (body_len + hyp_size mu) iname niargs iargs
            levels inst local mus
      | Theorem (nm, sq, naxs, prf, prf_orig, summ) ->
          let nm = Option.map (fun nm -> tweak iname (unit_name mu nm)) nm in
          let e = exprify_sequent sq @@ mu in
          let e = app_expr (resub_for body_len niargs iargs inst) e in
          (* The times of the facts of the sequent were computed in the
             instantiated module.  They do not survive the substitution of
             the instance (a constant hypothesis holds always, the state
             predicate that replaces it does not): forget them.
             `normalize` computes them again in this module when it
             anonymizes the theorem (`Expr.Temporal_props.unset_time`). *)
          let e = Expr.Temporal_props.unset_time e in
          let e = lambdify e inst niargs in
          let sq =
            match e.core with
            | Sequent sq -> sq
            (* The assumptions that the theorem got in the instantiated
               module are now in the `LAMBDA`. *)
            | _ -> {context = Deque.empty ; active = e}
          in
          let prf = Omitted (Elsewhere (Util.get_locus mu)) @@ mu in
          let mu = localized
              (Theorem (nm, sq, naxs, prf, prf_orig, summ) @@ mu) in
          (* the parameters of an instance within the instantiated module
             come after those of this one *)
          let inner =
            Option.default [] (query mu Proof.T.Props.argument_levels) in
          let mu = assign mu Proof.T.Props.argument_levels (levels @ inner) in
          localize (mu :: body) (body_len + hyp_size mu) iname niargs iargs
            levels inst local mus
      | Mutate (`Hide, _) ->
          localize body body_len iname niargs iargs levels inst local
            mus
      | Mutate (`Use _, us) ->
          let (_, mus) =
            M_subst.app_modunits (shift (- (List.length us.Proof.T.facts))) mus
          in
          localize body body_len iname niargs iargs levels inst local
            mus
      | Submod _ ->
          localize body body_len iname niargs iargs levels inst local
            mus
      | Constants _
      | Recursives _
      | Variables _
      | Definition _
      | Anoninst _ ->
          (* the instancee has been normalized before, so there
           * should not be any parameters or (unnamed) instances. *)
          Errors.bug ~at:inst "Module.Elab.localize"
    end


(* The following function appears complex, but is actually pretty
 * straightforward. Do not be awed by its length, but instead try to
 * understand it piece by piece. *)

(* Instantiation does not distribute over `-+->`. See Specifying Systems:
Section 10.7 (page 156) introduces the operator, Section 16.2.4 (page 314)
defines it, and Section 17.8 (pages 334--337) gives formula (17.8). Rule 1
on page 337 replaces each `F -+-> G` by (17.8) before the instance
substitution, as for `ENABLED` and `\cdot`. That rewrite is not
implemented. Reject the operator here, once instantiation is about to
substitute without it, rather than while parsing. A `-+->` that is never
instantiated is left unchanged. Proofs have already been erased and are
not substituted. *)
let instantiated_actplus cx body =
    (* The first `-+->` in the body, or nothing if there is none. *)
    let found = ref None in
    let base = Deque.size cx in
    (* Definitions already entered through an `Ix`, so a recursive
    operator is not expanded again. *)
    let entered = ref [] in
    (* Follow an `Ix` into the operator it names, including one defined
    in an enclosing module. *)
    let visitor = object (self)
        inherit [unit] Expr.Visit.iter as super
        method expr scx e =
            match !found with
            | Some _ -> ()
            | None -> begin match e.core with
                | Internal Builtin.Actplus
                | Apply ({core = Internal Builtin.Actplus}, _) ->
                    found := Some e
                | Ix n -> begin
                    let cx = snd scx in
                    (* Already visited as a unit of this module. *)
                    if n <= Deque.size cx - base then () else
                    match Deque.nth ~backwards:true cx (n - 1) with
                    | Some ({core = Defn ({core =
                            Operator (_, body) | Bpragma (_, body, _)},
                            _, _, _)} as hyp)
                      when not (List.exists (fun h -> h == hyp) !entered) ->
                        entered := hyp :: !entered ;
                        self#expr ((), Expr.T.cx_front cx n) body
                    | _ -> ()
                    end
                | _ -> super#expr scx e
                end
    end in
    (* Visit definitions, axioms, theorems, and anonymous instances.
    Skip declarations, submodules, and `USE`/`HIDE`. *)
    let rec units cx mus =
        if !found <> None then ()
        else match mus with
        | [] -> ()
        | mu :: mus ->
            begin match mu.core with
            | Definition (df, _, _, _) ->
                ignore (visitor#defn ((), cx) df)
            | Axiom (_, e) ->
                visitor#expr ((), cx) e
            | Theorem (_, sq, _, _, _, _) ->
                ignore (visitor#sequent ((), cx) sq)
            | Anoninst (inst, _) ->
                visitor#instance ((), cx) inst
            | Constants _ | Recursives _ | Variables _ | Mutate _ | Submod _ ->
                ()
            end ;
            let cx = Deque.append_list cx (M_t.hyps_of_modunit mu) in
            units cx mus
    in
    units cx body ;
    !found


(* A parameter of a parametrized `INSTANCE` that is substituted for a constant
of a module that is not a constant module: `I(a) == INSTANCE M WITH c <- a`.
TLA+ requires a constant-level argument in every `I(e)!D`, and SANY checks it.
Nothing checks it for the TLAPM parser, so there `I(x)!D` exists for a
variable `x`, and it means the formula obtained by substitution.

`ENABLED A` and `A \cdot B` are rewritten before the substitution
(`lambdify_enabled_cdot`), and this rewriting gives `I(x)!D` the same
meaning: `Expr.Action.lambdify` keeps a constant of the
module where it is written, with its prime (`ENABLED (c' # c)` becomes
`\E r:  ENABLED (a' # a)`, not `a # a`), and likewise in the second argument
of `\cdot`, where an unprimed constant is evaluated in the intermediate
state. So no instance is refused because of the places where a constant
occurs. *)


let instantiate
        anon
        (scope: scope)
        cx
        (instance: Expr.T.instance wrapped)
        ~local
        ~iname =
    let tla_module = find_instantiated_module instance scope in
        let module_name = instance.core.inst_mod in
        (* let mule = tla_module in *)
    (* Proofs and submodules are not instantiated. *)
    let tla_module =
        let body = List.filter_map (fun mu ->
            match mu.core with
            | Submod _ -> None
            | _ -> Some (remove_pf mu)) tla_module.core.body in
        { tla_module.core with body } @@ tla_module in
    let cx = extend_context cx instance.core.inst_args in
    assert_parameters_are_visible instance tla_module ;
    (* compute the substitution *)
    let module_parameters = module_parameters tla_module in
    let inst = instance in
        (* let mule_params = module_parameters in *)
    let substitution_map = instance_substitution_to_map instance in
        (* let subst = substitution_map in *)
    assert_instance_substitutes_declared_identifiers
        substitution_map
        module_parameters
        module_name;
    let subst = complete_with_statement_params
                    instance substitution_map
                    module_parameters (scope.find_name cx) in
    let subst = anonymize_substitution anon cx subst in
    let body = instantiated_body instance scope cx tla_module subst in
    check_substitution_levels instance cx body subst;
    let levels = argument_levels instance cx body subst in
    (* lambdify `ENABLED` and `\cdot` *)
    let body = lambdify_enabled_cdot cx body in
    begin match instantiated_actplus cx body with
    | None -> ()
    | Some e ->
        Errors.fatal ~at:e
            "Cannot instantiate module %s because it uses -+-> here. \
             Substituting into -+-> does not preserve its meaning. \
             Specifying Systems, Section 17.8, requires replacing it by \
             formula (17.8) before substitution, and TLAPM does not \
             implement that rewrite. Replace this -+-> by formula (17.8) \
             in the instantiated module, or avoid instantiating a module \
             that uses -+->."
            instance.core.inst_mod
    end ;
    (* apply the substitution *)
    let body = apply_subst [] 0 subst body in
    let niargs = List.length inst.core.inst_args in
    let iargs = List.init niargs (fun k ->
        assign (Ix (niargs - k) @@ inst) Expr.Deref.instance_argument ()) in
    let body = localize [] 0 iname niargs iargs levels inst local body in
    let holds units e =
        let hyps = Stdlib.List.concat_map hyps_of_modunit (List.rev units) in
        known_assumption scope (Deque.append_list cx hyps) e <> None in
    localize_axioms ~holds niargs body


(******************************************************************************)
(* Anonymization (replacement of named variables and constants by
de Bruijn indices).
*)

let anon = object (self : 'self)
  inherit Proof.Anon.anon as super

  val mutable scope : scope = {
    find_module = (fun _ -> None) ;
    find_name = Expr.Anon.anon#find_name ;
    find_unit = (fun _ -> None) ;
    assumptions = []
  }

  (* To be called before the methods below are applied to a unit. *)
  method enter s = scope <- s

  method scope = scope

  method find_name cx name = scope.find_name cx name

  method proof scx pf =
    let pf = super#proof scx pf in
    match pf.core with
    | By (us, only) ->
        By (with_known_hypotheses scope (snd scx) us, only) @@ pf
    | _ -> pf

  method defns scx dfs =
    match dfs with
    | {core = Instance (nm, inst)} as df :: dfs ->
        let submus =
          instantiate self scope (snd scx) (inst @@ df) ~local:Local ~iname:nm
        in
        let rec make_defs sofar = function
          | [] -> List.rev sofar
          | mu :: mus ->
              begin match mu.core with
              | Definition (df, _, _, _) -> make_defs (df :: sofar) mus
              | Theorem (Some _, _, _, _, _, _) ->
                (* Later definitions can mention the name of the theorem, so
                it is defined here too.  Nothing can mention the fact. *)
                let (_, mus) = M_subst.app_modunits (shift (-1)) mus in
                begin match M_t.hyps_of_modunit mu with
                | {core = Defn (df, _, _, _)} :: _ ->
                    let df = remove df Proof.T.Props.argument_levels in
                    make_defs (df :: sofar) mus
                | _ -> Errors.bug ~at:mu "Module.Elab.anon#defns"
                end
              | Constants _
              | Recursives _
              | Variables _
              | Axiom _
              | Theorem (None, _, _, _, _, _)
              | Submod _
              | Mutate _
              | Anoninst _ ->
                let mu_hyps = M_t.hyps_of_modunit mu in
                let n_hyps = List.length mu_hyps in
                let (_, mus) = M_subst.app_modunits (shift (-n_hyps)) mus in
                make_defs sofar mus
              end
        in
        (* The bodies of these definitions carry the marks "constant"
           (`Expr.Constness`) that they had in the instantiated module,
           where they were computed before the substitution of the instance.
           The time of a fact that mentions such a definition is computed
           from this mark (`Expr.Temporal_props.compute_time`), so a stale
           mark makes an assumption about the current state hold always.
           Compute the marks again in the context of the instance, as
           `normalize` does for an INSTANCE at the level of the module. *)
        let const_visitor =
          object inherit Expr.Constness.const_visitor end in
        let rec constness cx = function
          | [] -> []
          | df :: dfs ->
              let df = const_visitor#defn ((), cx) df in
              let cx = Deque.snoc cx (Defn (df, User, Visible, Local) @@ df) in
              df :: constness cx dfs
        in
        let idfs = constness (snd scx) (make_defs [] submus) in
        self#defns scx (idfs @ dfs)
    | _ ->
        super#defns scx dfs
end

(******************************************************************************)

(******************************************************************************)

(* What is known at a place of the module that is elaborated, see `M_scope`. *)
type known = {
  names : M_scope.meaning M_scope.t;
  modules : mule list M_scope.t;
    (* the submodules that are visible, as other modules see them
    (`M_scope.closed_prop`); several if modules that are extended contain
    different submodules with the same name *)
  units : int M_scope.Units.t;
    (* the units that the context contains, each with the position of its
    first hypothesis *)
  contents : modunit IntMap.t;
    (* the units that the context contains, by position, each as it is there *)
  imports : (int * modunit) list;
    (* for a submodule: the units of its context that the modules that it
    extends contain, each with its position and as it is in this context *)
  assumptions : (M_scope.id * int) list;
    (* the assumptions that the context contains, each with the position of the
    fact *)
  locals : int list StringMap.t;
    (* the positions of the local definitions among the units of the module,
    by their names without suffix *)
}


let already_defined ~at what name =
    Errors.err ~at
        "The %s %s is already defined or declared." what name;
    failwith "Module.Elab: name defined twice"


(* The hypothesis at a position of the context, as it is at the end. *)
let hyp_at cx position =
    let index = Deque.size cx - position in
    let hyp = Option.get (Deque.nth ~backwards:true cx (index - 1)) in
    app_hyp (shift index) hyp


let same_module (m : mule) (m' : mule) =
    query m M_scope.unit_prop = query m' M_scope.unit_prop


let same_declaration earlier later =
    match earlier.core, later.core with
    | Flex _, Flex _ -> true
    | Fresh (_, shp, Constant, Unbounded),
      Fresh (_, shp', Constant, Unbounded) -> shp = shp'
    | _ -> false


(* The scope of a unit of the module `id` that is elaborated in the context
`cx`. *)
let scope_of ~at mcx known id cx =
    (* a submodule of the module or of an enclosing one, and not one of a
    module that is extended *)
    let written_here (m : mule) =
        match query m M_scope.unit_prop with
        | Some (inner, _) ->
            let parent = String.sub inner 0 (String.rindex inner '!') in
            id = parent || String.starts_with ~prefix:(parent ^ "!") id
        | None -> false in
    let find_module name =
        match M_scope.find known.modules name with
        | Some { meaning = _ :: _ :: _ ; _ } ->
            Errors.err ~at
                "The name %s is ambiguous: two of the extended modules \
                 contain different submodules with this name." name;
            failwith "Module.Elab: ambiguous module"
        | Some { meaning = [meaning] ; _ }
          when StringMap.mem name mcx && not (written_here meaning) ->
            (* SANY does not always find such a submodule, and then reads
            the file. *)
            Errors.err ~at
                "The name %s stands for a submodule of a module that is \
                 extended, and there is a file with this name too." name;
            failwith "Module.Elab: ambiguous module"
        | Some { meaning = [meaning] ; _ } -> Some meaning
        | Some { meaning = [] ; _ } | None ->
            match StringMap.find_opt name mcx with
            | Some {core = {stage = Parsed}} ->
                Errors.err ~at
                    "The module %s is used here before it is known: modules \
                     cannot extend or instantiate each other in a circle."
                    name;
                failwith "Module.Elab: circular dependency"
            | found -> found
    in
    let base = Deque.size cx in
    let find_name scx name =
        let size = Deque.size scx in
        (* What the unit itself declares comes first: bound identifiers,
        assumptions, steps of the proof. *)
        let depth = ref 0 in
        let found = Deque.find ~backwards:true scx (fun h ->
            incr depth ;
            !depth > size - base || Expr.Anon.hyp_is_named name h) in
        match found with
        | Some (depth, _) when depth < size - base -> found
        | _ ->
            match M_scope.find known.names name with
            | None -> None
            | Some { meaning = { position ; _ } ; _ } ->
                let depth = size - 1 - position in
                Some (depth,
                      Option.get (Deque.nth ~backwards:true scx depth))
    in
    let find_unit id = M_scope.Units.find_opt id known.units in
    { find_module ; find_name ; find_unit ;
      assumptions = known.assumptions }


(* The names that an elaborated unit gives to its hypotheses, each with the
number of the hypothesis. *)
let unit_names mu =
    match mu.core with
    | Constants cs ->
        List.mapi (fun k (nm, _) -> (nm, M_scope.Declaration, k)) cs
    | Variables vs ->
        List.mapi (fun k nm -> (nm, M_scope.Declaration, k)) vs
    | Recursives cs ->
        List.mapi (fun k (nm, _) -> (nm, M_scope.Definition, k)) cs
    (* the name of an assumption of an instance, see `localize_axioms` *)
    | Definition ({core = Operator (nm, _)}, Proof _, _, _)
    | Axiom (Some nm, _)
    | Theorem (Some nm, _, _, _, _, _) -> [nm, M_scope.Fact_name, 0]
    | Definition ({core = Operator (nm, _) | Instance (nm, _)
                          | Bpragma (nm, _, _) | Recursive (nm, _)}, _, _, _) ->
        [nm, M_scope.Definition, 0]
    | Axiom (None, _) | Theorem (None, _, _, _, _, _)
    | Submod _ | Mutate _ | Anoninst _ -> []


(* Whether the names of the unit are not visible outside of its module. *)
let is_local mu =
    match mu.core with
    | Definition (_, _, _, Local) -> true
    | _ -> has mu M_scope.local_prop


(* `known` with the unit `mu`, whose hypotheses are at `position`.  It can be a
definition with the same text as the one that is there already. *)
let with_unit known position mu =
    match query mu M_scope.unit_prop with
    | None -> known
    | Some id ->
        let units = M_scope.Units.add id position known.units in
        let assumptions = match mu.core with
            | Axiom _ -> (id, position + hyp_size mu - 1) :: known.assumptions
            | _ -> known.assumptions in
        let contents = if hyp_size mu = 0
                || IntMap.mem position known.contents
            then known.contents
            else IntMap.add position mu known.contents in
        { known with units ; contents ; assumptions }


let with_local known position mu =
    match mu.core with
    | Definition ({core = Operator (nm, _) | Bpragma (nm, _, _)},
                  _, _, Local) ->
        let name = M_scope.unsalted nm.core in
        let others =
            Option.default [] (StringMap.find_opt name known.locals) in
        { known with
          locals = StringMap.add name (position :: others) known.locals }
    | _ -> known


(* The position of a definition that has the same text as `df`, which is in
the context `cx`: the one that the name `nm` means, or for a local definition
one of the local definitions of this module with the same name.  A local
definition cannot be named in other modules, so it is one only with a
definition of the same status: if proofs expand it, they expand the other one
too.  [inherited] says whether this can be a definition of an enclosing
module. *)
let same_definition ~inherited known cx (nm : hint) (df, wd, vis, ex) =
    let same position =
        match (hyp_at cx position).core with
        | Defn ({core = Operator _ | Bpragma _} as earlier, wd', vis', _) ->
            (ex <> Local || (wd = wd' && vis = vis'))
            && Expr.Eq.same_text earlier df
        | _ -> false in
    let meant = match M_scope.find known.names nm.core with
        | Some { meaning ; inherited = outside }
          when inherited || not outside -> [meaning.position]
        | _ -> [] in
    let locals = if ex <> Local then []
        else Option.default []
            (StringMap.find_opt (M_scope.unsalted nm.core) known.locals) in
    List.find_opt same (meant @ locals)


(* The unit under another name, to which nothing refers: the name means
something else in the module.  As no proof can name the definition, it is
always expanded. *)
let hidden mu =
    match mu.core with
    | Definition (df, wd, _, _) ->
        let df = match df.core with
            | Operator (nm, e) -> Operator (salt nm, e) @@ df
            | Bpragma (nm, e, l) -> Bpragma (salt nm, e, l) @@ df
            | _ -> df in
        let wd = match wd with Proof _ -> wd | _ -> Builtin in
        Definition (df, wd, Visible, Local) @@ mu
    | Axiom (nm, e) ->
        assign (Axiom (Option.map salt nm, e) @@ mu) M_scope.local_prop ()
    | Theorem (nm, sq, naxs, prf, prf_orig, summ) ->
        assign (Theorem (Option.map salt nm, sq, naxs, prf, prf_orig, summ)
                @@ mu) M_scope.local_prop ()
    | _ -> assign mu M_scope.local_prop ()


(* The submodule as other modules see it, see `M_scope.closed_prop`. *)
let closed m = Option.default m (query m M_scope.closed_prop)


(* What a unit of an extended module is in the module that extends it: its
theorems are proved elsewhere, and `USE` and `HIDE` are not exported.  The
name of a local definition cannot be used there, so the definition is always
expanded.  `sub` moves the unit into a context of size `into`. *)
let rec extended_unit sub ~into mu =
    match mu.core with
    | Definition (df, _, _, Local) ->
        M_subst.app_modunit sub
            (Definition (df, Builtin, Visible, Local) @@ mu)
    | Theorem (nm, sq, naxs, _, prf_orig, summ) ->
        let prf = Omitted (Elsewhere (Util.get_locus mu)) @@ mu in
        M_subst.app_modunit sub
            (Theorem (nm, sq, naxs, prf, prf_orig, summ) @@ mu)
    | Submod m -> (sub, Submod (extended_module sub ~into m) @@ mu)
    | _ -> M_subst.app_modunit sub mu

and extended_units sub ~into = function
    | [] -> []
    | mu :: mus ->
        let n = hyp_size mu in
        match mu.core with
        | Mutate _ -> extended_units (dropped n sub) ~into mus
        | _ ->
            let (sub', mu) = extended_unit sub ~into mu in
            mu :: extended_units sub' ~into:(into + n) mus

and extended_module sub ~into m =
    let m = closed m in
    { m.core with body = extended_units sub ~into m.core.body ;
                  defdepth = into } @@ remove m M_scope.hidden_prop


(* The units of a module, each with its identity. *)
let identified (m : mule) =
    List.mapi (fun k mu ->
        if has mu M_scope.unit_prop then mu
        else assign mu M_scope.unit_prop (m.core.name.core, k)) m.core.body


(* The unit `found` with the names and the status of `mu`, which is the same
unit in another module.  A definition can also be the same as the name of an
assumption or theorem: an instance makes such definitions. *)
let named_as mu found =
    match mu.core, found.core with
    | Definition (df, wd, vis, ex), _ ->
        let df = match df.core, hyps_of_modunit found with
            | Operator (nm, _),
              {core = Defn ({core = Operator (_, e)}, _, _, _)} :: _ ->
                Operator (nm, e) @@ df
            | Bpragma (nm, _, l),
              {core = Defn ({core = Bpragma (_, e, _)}, _, _, _)} :: _ ->
                Bpragma (nm, e, l) @@ df
            | Recursive _, _ -> df
            | _ -> Errors.bug ~at:mu "Module.Elab.named_as" in
        Definition (df, wd, vis, ex) @@ mu
    | Axiom (nm, _), Axiom (_, e) -> Axiom (nm, e) @@ mu
    | Theorem (nm, _, _, _, _, _),
      Theorem (_, sq, naxs, prf, prf_orig, summ) ->
        Theorem (nm, sq, naxs, prf, prf_orig, summ) @@ mu
    | (Constants _ | Variables _ | Recursives _), _ -> mu
    | _ -> Errors.bug ~at:mu "Module.Elab.named_as"


(* `EXTENDS ex` in a module with the context `cx`: the context gets the units
of `ex` that it does not contain yet, and `emit` is called with these units;
the names that `ex` exports get the meanings that they have in `ex`.  Nothing
is looked up by name.  The context of `ex` is a prefix of `cx`.  The first
`outside` hypotheses of `cx` are those of the enclosing modules. *)
let extend ~at ~emit ~outside known cx (ex : mule) =
    let rec copy known cx sub = function
        | [] -> (known, cx)
        | mu :: mus ->
            let n = hyp_size mu in
            let into = Deque.size cx in
            let named known position mu =
                if is_local mu then known
                else List.fold_left (fun known (nm, kind, k) ->
                    let meaning = { M_scope.position = position + k ; kind } in
                    { known with names =
                        M_scope.extend known.names nm.core meaning })
                    known (unit_names mu) in
            (* The hypotheses of `mu` are at `position` already. *)
            let present known position =
                let sub = List.fold_left (fun sub k ->
                    scons (Ix (into - position - k) @@ mu) sub)
                    sub (List.init n Fun.id) in
                copy (named known position mu) cx sub mus in
            let import known position =
                if position >= outside || List.mem_assoc position known.imports
                then known
                else
                    (* As the context has it: `mu` can refer to a unit that
                    this module gets now, although the context has another
                    one with the same text. *)
                    let (_, mu) = extended_unit (shift (outside - position))
                        ~into:outside
                        (named_as mu (IntMap.find position known.contents)) in
                    { known with imports = (position, mu) :: known.imports } in
            let present known position =
                present (import known position) position in
            let found = Stdlib.Option.bind (query mu M_scope.unit_prop)
                (fun id -> M_scope.Units.find_opt id known.units) in
            match mu.core, found with
            | Mutate _, _ -> copy known cx (dropped n sub) mus
            | Submod m, _ ->
                let name = m.core.name.core in
                let others = Option.default []
                    (M_scope.find_own known.modules name) in
                if List.exists (same_module m) others then
                    copy known cx sub mus
                else begin
                    let m = extended_module sub ~into m in
                    emit (Submod m @@ mu) ;
                    let modules =
                        M_scope.add known.modules name (others @ [m]) in
                    copy { known with modules } cx sub mus
                end
            | _, Some position -> present known position
            | _, None ->
                let (sub', mu') = extended_unit sub ~into mu in
                (* A definition with the text of the one that its name means
                is this one, but the module needs its own units instead of
                those of an enclosing module, with their identities. *)
                let earlier = match mu'.core with
                    | Definition ({core = Operator (nm, _)
                                          | Bpragma (nm, _, _)} as df,
                                  wd, vis, ex) ->
                        same_definition ~inherited:false known cx nm
                            (df, wd, vis, ex)
                    | _ -> None in
                match earlier with
                | Some position ->
                    present (with_unit known position mu) position
                | None ->
                    (* The name keeps the meaning that it has from the module
                    that is extended first. *)
                    let taken = not (is_local mu) && List.exists
                        (fun ((nm : hint), kind, _) ->
                            match M_scope.find_own known.names nm.core with
                            | None -> false
                            | Some earlier when earlier.M_scope.kind = kind ->
                                Errors.warn ~at
                                    "Two of the modules that are extended \
                                     declare or define %s. These are \
                                     different things, and the name stands \
                                     for the first one."
                                    nm.core ;
                                true
                            | Some _ -> already_defined ~at "name" nm.core)
                        (unit_names mu) in
                    let mu' = if taken then hidden mu' else mu' in
                    emit mu' ;
                    let cx = Deque.append_list cx (hyps_of_modunit mu') in
                    let known = with_local (with_unit known into mu') into mu' in
                    copy (named known into mu') cx sub' mus
    in
    let depth = ex.core.defdepth in
    if depth > Deque.size cx then Errors.bug ~at "Module.Elab.extend" ;
    copy known cx (shift (Deque.size cx - depth)) (identified ex)


(* The elaborated submodule `m` as other modules see it: with the units that it
has from the modules that it extends, also those that its context contains.
`known` is what is known at its end. *)
let closed_module known (m : mule) =
    let outside = m.core.defdepth in
    let imports = List.sort ~cmp:(fun (p, _) (q, _) -> compare p q)
        known.imports in
    let places = Hashtbl.create 16 in
    let into = List.fold_left (fun into (position, mu) ->
        List.iter (fun k -> Hashtbl.replace places (position + k) (into + k))
            (List.init (hyp_size mu) Fun.id) ;
        into + hyp_size mu) outside imports in
    let moving = moving ~from:outside
        ~lowest:(List.fold_left (fun p (q, _) -> min p q) outside imports)
        (fun position ->
            Option.default position (Hashtbl.find_opt places position)) in
    let copy (position, mu) =
        let exported = is_local mu || List.for_all
            (fun ((nm : hint), _, k) ->
                match M_scope.find_own known.names nm.core with
                | Some { position = p ; _ } -> p = position + k
                | None -> false) (unit_names mu) in
        snd (M_subst.app_modunit
            (moving ~into:(Hashtbl.find places position))
            (if exported then mu else hidden mu)) in
    { m.core with
        body = List.map copy imports
            @ extended_units (moving ~into) ~into m.core.body ;
        important = false } @@ m


(* The units that a module contains, and those that come from an instance,
which have been anonymized. *)
type source = Written | Instantiated


let rec normalize mcx cx m =
    let known = { names = M_scope.empty ; modules = M_scope.empty ;
                  units = M_scope.Units.empty ;
                  contents = IntMap.empty ; imports = [] ;
                  assumptions = [] ;
                  locals = StringMap.empty } in
    let (m, summ) = Expr.Levels.releasing_contexts (fun () ->
        normalize_in mcx known m.core.name.core cx m) in
    (StringMap.add m.core.name.core m mcx, m, summ)


(* `known` is what the enclosing modules know at the place of `m`, where their
context is `cx`; `id` is the module of the `M_scope.id` of the units of `m`. *)
and normalize_in mcx known id cx m =
  let origbody = m.core.body in
  let prefix = ref Deque.empty in
  let emit mu = prefix := Deque.snoc !prefix mu in
  let serial = ref 0 in
  let gencx = cx in
  let outside = Deque.size gencx in
  let enclosing = known.names in
  let assumed = List.map fst known.assumptions in
  let known = { known with
    names = M_scope.inherit_all known.names ;
    modules = M_scope.inherit_all known.modules ;
    imports = [] ;
    locals = StringMap.empty } in
  let (known, cx) = List.fold_left (fun (known, cx) (name : hint) ->
    match (scope_of ~at:name mcx known id cx).find_module name.core with
    | Some ex -> extend ~at:name ~emit ~outside known cx ex
    | None ->
        Errors.err ~at:name "Unknown module %S" name.core ;
        failwith "Module.Elab: unknown module") (known, cx) m.core.extendees in
  let nameless = List.filter_map (fun { M_scope.position ; kind } ->
      if kind = M_scope.Definition then Some position else None)
      (M_scope.hidden ~inherited:enclosing known.names) in
  (* The unit `mu` of this module, with what it declares. *)
  let add known cx mu =
    incr serial ;
    let mu = assign mu M_scope.unit_prop (id, !serial) in
    emit mu ;
    let size = Deque.size cx in
    let names = List.fold_left (fun names (nm, kind, k) ->
        M_scope.add names nm.core
            { M_scope.position = size + k ; kind })
        known.names (unit_names mu) in
    let known = with_local (with_unit { known with names } size mu) size mu in
    (known, Deque.append_list cx (hyps_of_modunit mu))
  in
  let rec spin known cx = function
    | [] -> (known, cx)
    | (mu, source) :: mus ->
      begin
        let scope = scope_of ~at:mu mcx known id cx in
        anon#enter scope ;
        let print cx mu s =
            let hs = hyps_of_modunit mu in
            let pr_mu ff =
                ignore (M_fmt.pp_print_modunit (cx, Ctx.dot) ff mu) in
            let pr_seq ff =
                ignore (Expr.Fmt.pp_print_sequent (cx, Ctx.dot) ff
                               {context = Deque.of_list hs;
                                active = (At false) @@ mu}) in
            Util.eprintf ~debug:"inst" ~at:mu
                         "((%s)) modunit = %thyps = %t@." s
                         pr_mu pr_seq
            in
        let continue known cx mu s =
            print cx mu s;
            let (known, cx) = add known cx mu in
            spin known cx mus
        in
        let const_visitor =
            object inherit Expr.Constness.const_visitor end in
        (* Whether the name has a meaning already.  As for SANY, it keeps this
        meaning if the new one comes from an instance, or if both are names
        of assumptions or theorems.  The unit then becomes local and gets
        another name, which nothing refers to.  Everything else is an
        error. *)
        let redundant ~fact (nm : hint) =
            match M_scope.find known.names nm.core with
            | None -> false
            | Some { meaning = { kind ; _ } ; _ } ->
                if source = Written then begin
                    if not (fact && kind = M_scope.Fact_name) then
                        already_defined ~at:nm "name" nm.core ;
                    Errors.warn ~at:nm
                        "The name %s has a meaning already, which it keeps."
                        nm.core
                end ;
                true in
        let map_proof cx nm sq naxs pf mu m = begin
        (* add a definition for the theorem if it is named,
        to the context `cx` within the theorem's proof
        *)
            let (cx, sq) =
                match nm with
                    | Some nm ->
                        let op_sq =
                            exprify_sequent (theorem_statement sq naxs) @@ nm in
                        let op = Operator (nm, op_sq) @@ mu in
                        (Deque.snoc
                            cx
                            (Defn (op, Proof Always, Visible, Export) @@ mu),
                            app_sequent (shift 1) sq)
                    | None ->
                        (cx, sq)
                    in
            (* compute level of sequent *)
            let sq_expr = Expr.Levels.compute_level cx (noprops (Sequent sq)) in
            let sq = match sq_expr.core with
                | Sequent sq -> sq
                | _ -> assert false
                in
            (* add the theorem's hypotheses to the context `cx` within
            the theorem's proof
            *)
            let cx = Deque.append cx sq.context in
            let time_flag = Expr.Temporal_props.check_time_change
                sq.context Always in
            Util.eprintf ~debug:"simplify" ~at:mu
                "@[<v0>Simplifying:@,  THEOREM %a@,  %a@]"
                    (Expr.Fmt.pp_print_expr (Deque.empty, Ctx.dot))
                    (exprify_sequent sq @@ mu)
                    (Proof.Fmt.pp_print_proof (cx, Ctx.dot))
                    pf;
            let pf = anon#proof ([], cx) pf in
            (* comment this condition check to generate proofs for
            all modules, including submodules, even when the parser
            marks submodules as not important.
            *)
            if m.core.important then
                Proof.Simplify.simplify cx sq.active pf time_flag
            else
                pf
            end
            in
        let create_instance inst cx mu ~local ~iname =
            Util.eprintf ~debug:"inst" ~at:mu
                "Instantiating: %t@."
                (fun ff -> ignore (M_fmt.pp_print_modunit (cx, Ctx.dot) ff mu));
            let submus =
                instantiate anon scope cx (inst @@ mu)
                    ~local:local ~iname:iname in
            (* iterate over the list of statements introduced by `INSTANCE`,
            concatenated with the remaining module units (the list `mus`).
            *)
            spin known cx (List.map (fun x -> (x, Instantiated)) submus @ mus)
            in
        match mu.core with
        | Anoninst (inst, loc) ->
            create_instance inst cx mu ~local:loc ~iname:("" @@ mu)
        | Definition ({core = Instance (nm, inst)}, _, _, ex) ->
            create_instance inst cx mu ~local:ex ~iname:nm
        | Definition ({core = Operator (nm, _)} as df, wd, vis, ex)
            (* treat pragma definitions as usual operator definitions *)
        | Definition ({core = Bpragma (nm, _, _)} as df, wd, vis, ex) ->
          begin
            let df = match source with
                | Instantiated -> df
                | Written -> anon#defn ([], cx) df in
            let df = const_visitor#defn ((), cx) df in
            let size = Deque.size cx in
            (* The definition is the hypothesis at `position`: the units that
            follow refer to this one. *)
            let merge known position =
                let mus, sources = List.split mus in
                let ix = Ix (size - position) @@ mu in
                let (_, mus) =
                    M_subst.app_modunits (scons ix (shift 0)) mus in
                spin known cx (List.combine mus sources) in
            let recursive = match M_scope.find known.names nm.core with
                | Some { meaning = { position ; _ } ; inherited = false ; _ } ->
                    begin match (hyp_at cx position).core with
                    | Defn ({core = Recursive _}, _, _, _) -> Some position
                    | _ -> None
                    end
                | _ -> None in
            match recursive, source with
            | Some position, _ -> merge known position
            | None, Written ->
                ignore (redundant ~fact:false nm) ;
                continue known cx (Definition (df, wd, vis, ex) @@ mu)
                    "Definition"
            | None, Instantiated ->
                let known_name = M_scope.find known.names nm.core <> None in
                (* Identical definitions are one definition. *)
                match same_definition ~inherited:true known cx nm
                    (df, wd, vis, ex) with
                | Some position ->
                    let kind = match wd with
                        | Proof _ -> M_scope.Fact_name
                        | _ -> M_scope.Definition in
                    let names = if known_name then known.names
                        else M_scope.add known.names nm.core { M_scope.position ; kind } in
                    merge { known with names } position
                | None when known_name ->
                    Errors.warn ~at:nm
                        "The name %s has a meaning already, which it keeps."
                        nm.core ;
                    continue known cx
                        (hidden (Definition (df, wd, vis, ex) @@ mu))
                        "Definition"
                | None ->
                    continue known cx (Definition (df, wd, vis, ex) @@ mu)
                        "Definition"
          end
        | Recursives _
        | Definition ({core = Recursive _}, _, _, _) ->
            (* FIXME eliminate redundant definitions here too *)
            continue known cx mu "Recursives"
        | Constants _
        | Variables _ ->
            (* One unit for each declaration.  A constant or variable that is
            declared again in the same way keeps its meaning, as for SANY,
            also in a submodule of the module that declares it. *)
            let declare (known, cx) decl =
                let name = hyp_name decl in
                let unit = match mu.core, decl.core with
                    | Constants _, Fresh (nm, shp, _, _) ->
                        Constants [nm, shp] @@ mu
                    | _, Flex nm -> Variables [nm] @@ mu
                    | _ -> Errors.bug ~at:mu "Module.Elab.normalize" in
                match M_scope.find known.names name with
                | None -> add known cx unit
                | Some { meaning = { position ; kind = Declaration } ; _ }
                  when same_declaration (hyp_at cx position)
                        decl
                    -> (known, cx)
                | Some _ -> already_defined ~at:decl "name" name
            in
            let (known, cx) =
                List.fold_left declare (known, cx) (hyps_of_modunit mu) in
            spin known cx mus
        | Axiom (nm, e) ->
            let e = anon#expr ([], cx) e in
            let e = const_visitor#expr ((), cx) e in
            (* an assumption holds at all times, so it must be constant *)
            if Expr.Levels.get_level (Expr.Levels.compute_level cx e) > 0
            then begin
              Errors.err ~at:e "Assumptions must be level 0 (Constant).";
              failwith "Module.Elab.normalize"
            end;
            (* An assumption is never dropped, even if its name is known:
            theorems can depend on it. *)
            let mu = match nm with
                | Some nm when redundant ~fact:true nm ->
                    assign (Axiom (Some (salt nm), e) @@ mu)
                        M_scope.local_prop ()
                | _ -> Axiom (nm, e) @@ mu in
            continue known cx mu "Axiom"
        | Theorem (nm, sq, naxs, pf, pf_orig, summ) ->
            let local = match nm with
                | Some nm -> redundant ~fact:true nm
                | None -> false in
            let nm = if local then Option.map salt nm else nm in
            begin
              let (_, sq) = anon#sequent ([], cx) sq in
              let (_, sq) = const_visitor#sequent ((),cx) sq in
              let pf = map_proof cx nm sq naxs pf mu m in
              let mu = Theorem (nm, sq, naxs, pf, pf_orig, summ) @@ mu in
              let mu = if local then assign mu M_scope.local_prop () else mu in
              continue known cx mu "Theorem"
            end
        | Mutate (uh, us) ->
            let us = anon#usable ([], cx) us in
            let mu = Mutate (uh, us) @@ mu in
            continue known cx mu "Mutate"
        | Submod m ->
            let name = m.core.name.core in
            if M_scope.find_own known.modules name <> None then
                already_defined ~at:m "submodule" name ;
            let inner = M_scope.submodule_id id name in
            let (m, _) = normalize_in mcx known inner cx m in
            let modules = M_scope.add known.modules name [closed m] in
            continue { known with modules } cx (Submod m @@ mu) "Submod"
        end
  in
  let (known, _cx) =
    spin known cx (List.map (fun x -> x, Written) m.core.body) in
    Util.eprintf ~debug:"noprinting" "%a"
        (fun fmt cx -> ignore (
            Expr.Fmt.pp_print_sequent (Deque.empty, Ctx.dot) fmt cx))
        ({context = _cx ; active = Ix(1) @@ m});
  let prefix = Deque.to_list !prefix in
  let maybe_salt mu =
    if has mu salt_prop then begin
      let mu = match mu.core with
        | Definition ({core = Operator (nm, e)} as df, wd, vis, ex) ->
            Definition (Operator (salt nm, e) @@ df, wd, vis, ex) @@ mu
        | Definition ({core = Instance (nm, ins)} as df, wd, vis, ex) ->
            Definition (Instance (salt nm, ins) @@ df, wd, vis, ex) @@ mu
        | _ ->
            Errors.bug ~at:mu "Module.Elab.normalize: has salt_prop"
      in remove mu salt_prop
    end else mu
  in
  let prefix = List.map maybe_salt prefix in
  let m = { m.core with body = prefix } @@ m in
  let m = if nameless = [] then m
    else assign m M_scope.hidden_prop nameless in
  let (m, obs, summ) =
    if m.core.important then M_gen.generate gencx m
    else (m, [], {
            sum_total = 0 ;
            sum_absent = 0, [] ;
            sum_omitted = 0, [] ;
            sum_suppressed = 0, []
          })
  in
  let m = match m.core.stage with
    | Special -> m
    | Parsed ->
        let stage = Final { final_named  = origbody
                          ; final_obs    = Array.of_list obs
                          ; final_status = (Unchecked, summ)
                          }
        in { m.core with stage = stage } @@ m
    | Final _ ->
        Errors.bug ~at:m "Elaborating a final module"
  in
  let m = { m.core with defdepth = outside } @@ m in
  let m = assign m M_scope.unit_prop (id, 0) in
  let m = assign m M_scope.assumptions_prop assumed in
  let m = if known.imports = [] then m
    else assign m M_scope.closed_prop (closed_module known m) in
  (m, summ)
