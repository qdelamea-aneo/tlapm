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


(* The assumptions of an instantiated module are not assumptions of the
module that contains the instance: each becomes an assumption of the theorems
that follow it. *)
let localize_axioms nparams body =
  let rec spin prefix = function
    | [] -> List.rev prefix
    | mu :: mus ->
        begin match mu.core with
        | Axiom (nm, e) ->
            let (prefix, e) =
                (* [NOTE] e is shifted by 1 and moved into mus, then
                 * mus is shifted by -1 before spinning *)
              match nm with
              | None ->
                  (prefix, app_expr (shift 1) e)
              | Some nm ->
                  let ex = if has mu M_scope.local_prop
                    then Local else Export in
                  ((Definition
                      (Operator (nm, e) @@ mu, Proof Always, Visible, ex)
                    @@ mu)
                   :: prefix,
                   Ix 2 @@ mu)
            in
            let rec insert_ax rinits n = function
              | [] -> List.rev rinits
              | mu :: mus ->
                  begin match mu.core with
                  | Theorem (nm, sq, naxs, prf,prf_orig, summ) ->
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
}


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


(* A submodule can extend a module that an enclosing module extends too.  Then
the constants and variables of this module are not parameters of the submodule,
but declarations of its context, and they stay what they are.  SANY writes
`x <- x` for them.  The instance without these substitutions; `cx` is its
context. *)
let without_enclosing_declarations
        anon cx (tla_module: M_t.mule) parameters
        (instance: Expr.T.instance wrapped) =
    let is_enclosing (nm, e) =
        not (StringSet.mem nm.core parameters) &&
        match (anon#expr ([], cx) e).core with
        | Ix n when Deque.size cx - n < tla_module.core.defdepth ->
            begin match Deque.nth ~backwards:true cx (n - 1) with
            | Some ({core = Flex _ | Fresh _} as h) -> hyp_name h = nm.core
            | _ -> false
            end
        | _ -> false
    in
    let inst_sub = List.filter
        (fun sub -> not (is_enclosing sub)) instance.core.inst_sub in
    { instance.core with inst_sub } @@ instance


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


let rec localize body body_len iname niargs iargs not_complained inst local =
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
          let wd = if ex = Local then Builtin else wd in
          let ex = if ex = Local then Local else local in
          let mu = Definition (Operator (nm, e) @@ df, wd, vis, ex) @@ mu in
          localize (mu :: body) (body_len + 1) iname niargs iargs
            not_complained inst local mus
      | Definition ({core = Bpragma (nm, e, meth)} as df, wd, vis, ex) ->
          (* This case is almost excaclty a duplicate of the previous one *)
          let nm = if ex = Local then salt nm else nm in
          let nm = tweak iname nm in
          let e = app_expr (resub_for body_len niargs iargs inst) e in
          let e = lambdify e inst niargs in
          let wd = if ex = Local then Builtin else wd in
          let ex = if ex = Local then Local else local in
          let mu =
            Definition (Bpragma (nm, e, meth) @@ df, wd, vis, ex) @@ mu
          in
          localize (mu :: body) (body_len + 1) iname niargs iargs
            not_complained inst local mus
      | Axiom (nm, e) ->
          let nm = Option.map (fun nm -> tweak iname (unit_name mu nm)) nm in
          let e = app_expr (resub_for body_len niargs iargs inst) e in
          if niargs > 0 && !not_complained then begin
            Errors.warn ~at:inst
              "%s\n%s@\n(%s)"
              "Instancing produces parametric axioms."
              "Such axioms will be forcibly hidden and cannot be cited."
              "This warning appears at-most once per INSTANCE declaration.";
            not_complained := false;
          end;
          let e = lambdify e inst niargs in
          let mu = localized (Axiom (nm, e) @@ mu) in
          localize (mu :: body) (body_len + hyp_size mu) iname niargs iargs
            not_complained inst local mus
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
          if niargs > 0 && !not_complained then begin
            Util.eprintf ~at:inst ~prefix:"Warning: "
              "%s@\n%s@\n(%s)"
              "Instancing produces parametric theorems."
              "Such theorems will be forcibly hidden and cannot be cited."
              "This warning appears at-most once per INSTANCE declaration.";
            not_complained := false;
          end;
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
          localize (mu :: body) (body_len + hyp_size mu) iname niargs iargs
            not_complained inst local mus
      | Mutate (`Hide, _) ->
          localize body body_len iname niargs iargs not_complained inst local
            mus
      | Mutate (`Use _, us) ->
          let (_, mus) =
            M_subst.app_modunits (shift (- (List.length us.Proof.T.facts))) mus
          in
          localize body body_len iname niargs iargs not_complained inst local
            mus
      | Submod _ ->
          localize body body_len iname niargs iargs not_complained inst local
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
    (* compute the substitution *)
    let module_parameters = module_parameters tla_module in
    let cx = extend_context cx instance.core.inst_args in
    let instance = without_enclosing_declarations
        anon cx tla_module module_parameters instance in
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
    (* bring mule body to here *)
    let cx_shift = Deque.size cx - tla_module.core.defdepth in
    assert (cx_shift >= 0);
    let body = tla_module.core.body in


    let body = List.map remove_pf body in
    let (_, body) = M_subst.app_modunits (shift cx_shift) body in
    check_substitution_levels instance cx body subst;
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
    let not_complained = ref true in
    let body = localize [] 0 iname niargs iargs not_complained inst local body
    in
    localize_axioms niargs body


(******************************************************************************)
(* Anonymization (replacement of named variables and constants by
de Bruijn indices).
*)

let anon = object (self : 'self)
  inherit Proof.Anon.anon as super

  val mutable scope : scope = {
    find_module = (fun _ -> None) ;
    find_name = Expr.Anon.anon#find_name
  }

  (* To be called before the methods below are applied to a unit. *)
  method enter s = scope <- s

  method scope = scope

  method find_name cx name = scope.find_name cx name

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

(* What has been declared and defined so far, in the module that is elaborated
and in the modules that contain it: the positions in the context, and the
submodules. *)
type known = {
  names : int M_scope.names;
  submodules : mule M_scope.names;
  places : int StringMap.t;
    (* for each submodule, the size of the context where it is written: what
    comes later in the enclosing modules is not visible in it *)
  copies : int StringMap.t;
    (* for each module of which a submodule contains a copy, because it extends
    it: the size of the context where this copy starts *)
}


(* The positions of the declarations or definitions that a name can stand for
in the module `origin`. *)
let positions known origin name =
    let accessible ~inside id position =
        List.for_all (fun submodule ->
            match StringMap.find_opt submodule known.places with
            | Some place -> position < place
            | None -> true) inside
        && match StringMap.find_opt id known.copies with
            | Some start -> position >= start
            | None -> true in
    M_scope.visible ~accessible known.names origin name


let ambiguous ~at what name =
    Errors.err ~at
        "The name %s is ambiguous: two of the extended modules contain \
         different %s with this name." name what;
    failwith "Module.Elab: ambiguous name"


let already_defined ~at what name =
    Errors.err ~at
        "The %s %s is already defined or declared." what name;
    failwith "Module.Elab: name defined twice"


(* A submodule can extend a module that an enclosing module extends too.  The
submodule does not contain the units of this module, because they are in its
context.  An instance `I` of the submodule has them nevertheless: `I!Q` is `Q`,
because the instance substitutes nothing for the declarations of the context
(see `without_enclosing_declarations`). *)
let with_enclosing_extensions known origin ~exported iname (inst: instance)
        (tla_module: M_t.mule) =
    let extends =
        match List.filter_map (fun mu -> query mu M_scope.origin_prop)
            tla_module.core.body with
        | origin :: _ -> origin.M_scope.extends
        | [] -> [] in
    let add names (name, position) =
        let name = iname ^ "!" ^ name in
        if position < tla_module.core.defdepth
            && M_scope.own names origin name = None
        then M_scope.add names origin ~exported name position
        else names in
    if inst.inst_args <> [] || iname = "" then known
    else { known with names = List.fold_left (fun names id ->
        List.fold_left add names (M_scope.exported known.names id))
        known.names extends }


(* The hypothesis at a position of the context, as it is at the end. *)
let hyp_at cx position =
    let index = Deque.size cx - position in
    let hyp = Option.get (Deque.nth ~backwards:true cx (index - 1)) in
    app_hyp (shift index) hyp


(* Whether two positions of the context have the same meaning. *)
let same_meaning cx p q =
    p = q ||
    match (hyp_at cx p).core, (hyp_at cx q).core with
    | Defn (d, _, _, _), Defn (e, _, _, _) -> Expr.Eq.same_text d e
    | _ -> false


(* The scope of the unit `mu`, which is written in the module `origin` and
elaborated in the context `cx` of the module. *)
let scope_of mcx known (origin: M_scope.origin) cx mu =
    let find_module name =
        match M_scope.visible known.submodules origin name with
        | [] -> StringMap.find_opt name mcx
        | [m] -> Some m
        | _ -> ambiguous ~at:mu "submodules" name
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
            let positions = positions known origin name in
            match List.rev positions with
            | [] -> None
            | p :: others ->
                if not (List.for_all (same_meaning cx p) others) then
                    ambiguous ~at:mu "declarations or definitions" name ;
                let depth = size - 1 - p in
                Some (depth,
                      Option.get (Deque.nth ~backwards:true scx depth))
    in
    { find_module ; find_name }


(* `known` with what the hypotheses `hyps` declare, which are added to a
context of size `size`. *)
let declare known origin ~exported size hyps =
    let add (names, position) h =
        let names = match h.core with
            | Fresh (nm, _, _, _) | Flex nm
            | Defn ({core = Operator (nm, _) | Instance (nm, _)
                          | Bpragma (nm, _, _) | Recursive (nm, _)}, _, _, _) ->
                M_scope.add names origin ~exported nm.core position
            | Fact _ | FreshTuply _ -> names
        in
        (names, position + 1)
    in
    let (names, _) = List.fold_left add (known.names, size) hyps in
    { known with names }


let same_declaration earlier later =
    match earlier.core, later.core with
    | Flex _, Flex _ -> true
    | Fresh (_, shp, Constant, Unbounded),
      Fresh (_, shp', Constant, Unbounded) -> shp = shp'
    | _ -> false


(* Several modules that are extended, or a module and one that it extends, can
declare the same constant or variable.  This is one declaration.  The position
of the first one, if there is one in the context `cx` of a module whose
enclosing modules have the context `outer`. *)
let earlier_declaration known ~outer cx decl =
    let nm = hyp_name decl in
    let same position =
        position >= Deque.size outer &&
        let earlier = hyp_at cx position in
        same_declaration earlier decl ||
        match earlier.core with
        | Flex _ | Fresh _ ->
            Errors.err ~at:decl
                "%s is declared twice, and the two declarations are \
                 different." nm;
            failwith "Module.Elab: different declarations"
        | _ -> false
    in
    List.find_opt same (M_scope.all known.names nm)


(* The units that a module contains, and those that come from an instance.
What an instance adds has been anonymized; the flag says whether the instance
exports it. *)
type source = Written | Instantiated of bool


let rec normalize mcx cx m =
    let origin = M_scope.root m.core.name.core in
    let known = { names = M_scope.empty ; submodules = M_scope.empty ;
                  places = StringMap.empty ; copies = StringMap.empty } in
    let (m, summ) = Expr.Levels.releasing_contexts (fun () ->
        normalize_in mcx known origin cx m) in
    (StringMap.add m.core.name.core m mcx, m, summ)


(* `origin` is that of the units that do not say it, see `M_scope`. *)
and normalize_in mcx known origin cx m =
  let origbody = m.core.body in
  let prefix = ref Deque.empty in
  let emit mu = prefix := Deque.snoc !prefix mu in
  let gencx = cx in
  let self = origin.M_scope.id in
  let rec spin known cx = function
    | [] -> cx
    | (mu, source) :: mus ->
      begin
        let origin =
            Option.default origin (query mu M_scope.origin_prop) in
        let scope = scope_of mcx known origin cx mu in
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
        let exported = match mu.core, source with
            | Definition (_, _, _, ex), _ -> ex <> Local
            | _, Written -> true
            | _, Instantiated exported -> exported
        in
        let continue ?(redundant = false) known cx mu s =
            emit mu;
            print cx mu s;
            let hyps = hyps_of_modunit mu in
            let known = if redundant then known
                else declare known origin ~exported (Deque.size cx) hyps in
            spin known (Deque.append_list cx hyps) mus
        in
        let const_visitor =
            object inherit Expr.Constness.const_visitor end in
        (* Whether the name has a meaning already.  As for SANY, it keeps this
        meaning if the new one is that of a named assumption or theorem, or
        comes from an instance.  Everything else needs a new name. *)
        let redundant ~fact nm =
            let has_meaning position =
                match (hyp_at cx position).core with
                | Defn ({core = Recursive _}, _, _, _) -> false
                | Defn _ ->
                    let named_fact =
                        position + 1 < Deque.size cx &&
                        match (hyp_at cx (position + 1)).core with
                        | Fact _ -> true
                        | _ -> false in
                    if source = Written && not (fact && named_fact) then
                        already_defined ~at:nm "name" nm.core ;
                    true
                | _ -> already_defined ~at:nm "name" nm.core in
            List.fold_left (fun found position ->
                has_meaning position || found) false
                (positions known origin nm.core) in
        let warn_redundant nm =
            Errors.warn ~at:nm
                "The name %s has a meaning already, which it keeps."
                nm.core in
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
            let from_instance x =
                (assign x M_scope.origin_prop origin,
                 Instantiated (local <> Local)) in
            let submus = List.map from_instance submus in
            let known = with_enclosing_extensions known origin
                ~exported:(local <> Local) iname.core inst
                (find_instantiated_module (inst @@ mu) scope) in
            spin known cx (submus @ mus)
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
                | Instantiated _ -> df
                | Written -> anon#defn ([], cx) df in
            let df = const_visitor#defn ((), cx) df in
            let mu = Definition (df, wd, vis, ex) @@ mu in
            let redundant = redundant ~fact:false nm in
            (* Merge identical operator definitions.  A submodule needs its
            own ones, because its instances have them. *)
            let size = Deque.size cx in
            let same_text position = match (hyp_at cx position).core with
                | Defn (earlier, _, _, _) -> Expr.Eq.same_text earlier df
                | _ -> false in
            let same position = match (hyp_at cx position).core with
                | Defn ({core = Recursive _}, _, _, _) ->
                    M_scope.own known.names origin nm.core = Some position
                | Defn (_, _, _, ex') ->
                    position >= Deque.size gencx && ex = ex'
                    && same_text position
                | _ -> false
            in
            match List.find_opt same (M_scope.all known.names nm.core) with
            | Some position ->
                let names = if redundant then known.names
                    else M_scope.add known.names origin ~exported
                        nm.core position in
                let known = { known with names } in
                let mus, sources = List.split mus in
                let ix = Ix (size - position) @@ mu in
                let (_, mus) =
                    M_subst.app_modunits (scons ix (shift 0)) mus in
                spin known cx (List.combine mus sources)
            | None ->
                if redundant && not (List.exists same_text
                        (positions known origin nm.core))
                    then warn_redundant nm ;
                continue ~redundant known cx mu "Definition"
          end
        | Recursives _
        | Definition ({core = Recursive _}, _, _, _) ->
            (* FIXME eliminate redundant definitions here too *)
            continue known cx mu "Recursives"
        | Constants _
        | Variables _ ->
            (* the declarations that the context does not contain yet *)
            let (known, keep) = List.fold_left (fun (known, keep) decl ->
                match earlier_declaration known ~outer:gencx cx decl with
                | None ->
                    let name = hyp_name decl in
                    (* A submodule can declare a constant or variable of an
                    enclosing module again.  SANY warns that the name still
                    has the first meaning.  Here it is a new one within the
                    submodule, about which less is known. *)
                    let of_enclosing position =
                        position < Deque.size gencx
                        && same_declaration (hyp_at cx position) decl in
                    if not (List.for_all of_enclosing
                            (positions known origin name)) then
                        already_defined ~at:decl "name" name ;
                    (known, true :: keep)
                | Some position ->
                    let names = M_scope.add known.names origin ~exported
                        (hyp_name decl) position in
                    ({ known with names }, false :: keep))
                (known, []) (hyps_of_modunit mu) in
            let keep = List.rev keep in
            let select xs = List.concat (List.map2 (fun keep x ->
                if keep then [x] else []) keep xs) in
            begin match mu.core with
            | Constants cs when List.mem false keep ->
                let cs = select cs in
                if cs = [] then spin known cx mus
                else continue known cx (Constants cs @@ mu) "Constants"
            | Variables vs when List.mem false keep ->
                let vs = select vs in
                if vs = [] then spin known cx mus
                else continue known cx (Variables vs @@ mu) "Variables"
            | _ -> continue known cx mu "Declarations"
            end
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
            let redundant = match nm with
                | None -> false
                | Some nm -> redundant ~fact:true nm in
            continue ~redundant known cx (Axiom (nm, e) @@ mu) "Axiom"
        | Theorem (nm, sq, naxs, pf, pf_orig, summ) ->
            let redundant = match nm with
                | None -> false
                | Some nm -> redundant ~fact:true nm in
            begin
              let (_, sq) = anon#sequent ([], cx) sq in
              let (_, sq) = const_visitor#sequent ((),cx) sq in
              let pf = map_proof cx nm sq naxs pf mu m in
              let mu = Theorem (nm, sq, naxs, pf, pf_orig, summ) @@ mu in
              continue ~redundant known cx mu "Theorem"
            end
        | Mutate (uh, us) ->
            let us = anon#usable ([], cx) us in
            let mu = Mutate (uh, us) @@ mu in
            continue known cx mu "Mutate"
        | Submod m ->
            let name = m.core.name.core in
            let inner = {
                M_scope.id = M_scope.submodule_id origin.id name;
                extends = []; parent = Some origin} in
            if origin.id = self
                && M_scope.own known.submodules origin name <> None then
                already_defined ~at:m "submodule" name ;
            let size = Deque.size cx in
            let copies = List.fold_left (fun copies mu ->
                match query mu M_scope.origin_prop with
                | Some origin -> StringMap.add origin.M_scope.id size copies
                | None -> copies) known.copies m.core.body in
            let known = { known with
                places = StringMap.add inner.id size known.places } in
            let (m, _) =
                normalize_in mcx { known with copies } inner cx m in
            let submodules = M_scope.add known.submodules origin
                ~exported:true name m in
            let known = { known with submodules } in
            continue known cx (Submod m @@ mu) "Submod"
        end
  in
  let _cx = spin known cx (List.map (fun x -> x, Written) m.core.body) in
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
    | Flat ->
        let stage = Final { final_named  = origbody
                          ; final_obs    = Array.of_list obs
                          ; final_status = (Unchecked, summ)
                          }
        in { m.core with stage = stage } @@ m
    | Parsed ->
        Errors.bug ~at:m "Elaborating an unflattened module"
    | Final _ ->
        Errors.bug ~at:m "Elaborating a final module"
  in
  ({ m.core with defdepth = Deque.size gencx } @@ m, summ)
