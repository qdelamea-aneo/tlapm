(* Dereferencing subexpression references.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Ext
open Property

open E_t
open E_subst
open E_fmt

module Visit = E_visit


let atomic : unit pfuncs = Property.make "Expr.Deref.atom"

let instance_argument = instance_argument

let recursive_function : unit pfuncs =
  Property.make "Expr.Deref.recursive_function"

(* The function that the recursive definition `op` writes, where `name` stands
for the function that is defined. *)
let rec function_of_definition ~name op = match op.core with
  | Choose (_, None, {core = Apply (_, [_ ; fcn])})
      when has op recursive_function ->
      app_expr (scons name (shift 0)) fcn
  | Lambda (vs, ({core = Choose _} as e)) when has e recursive_function ->
      (* a definition of an instance with parameters *)
      let count = List.length vs in
      let args = List.init count (fun k ->
        assign (Ix (count - k) @@ op) instance_argument ()) in
      let name = app_expr (shift count) name in
      let name = normalize name args @@ name in
      Lambda (vs, function_of_definition ~name e) @@ op
  | _ -> op

let clean =
  let cleaner = object (self : 'self)
    inherit [unit] Visit.map as super
    method expr scx e =
      let e = match e.core with
        | Parens (e, _) -> self#expr scx e
        | _ -> super#expr scx e
      in
      remove e atomic
  end in
  fun e -> cleaner#expr ((), Deque.empty) e

let paren_clean =
  let cleaner = object (self : 'self)
    inherit [unit] Visit.map as super
    method expr scx e = match e.core with
      | Let (ds, body) -> Let (ds, self#expr scx body) @@ e
      | Parens (e, _) -> self#expr scx e
      | _ -> super#expr scx e
  end in
  fun e -> cleaner#expr ((), Deque.empty) e

let badexp = Opaque "$Bad" @@ nowhere
let is_badexp e = match e.core with
  | Opaque "$Bad" -> true
  | _ -> false

exception Found
let mentions_last k e =
  let vtor = object (self : 'self)
    inherit [unit] Visit.iter as super

    method expr (((), cx) as scx) e = match e.core with
      | Ix n ->
          let n = n - Deque.size cx in
          if 0 < n && n <= k then raise Found
      | _ -> super#expr scx e
  end in
  try vtor#expr ((), Deque.empty) e ; false
  with Found -> true

(* The body of a wrapper of `ENABLED` or `\cdot` (`E_wrapper`) is not a
subexpression of the instantiated formula: it does not denote the argument of
the operator with the substitution applied, and its parameters are not
identifiers bound around a label of the module.  So no subexpression name can
lead into it. *)
let instantiated_action_operator_error e what =
  let msg = Printf.sprintf
      "%s names a part of the argument of ENABLED or \\cdot in a \
       definition of an instantiated module. TLAPM does not support such \
       a subexpression name: the argument is rewritten when the module is \
       instantiated." what in
  Errors.warning := true ;
  Errors.set e msg ;
  Util.eprintf ~at:e "%s" msg ;
  failwith "Expr.Deref: instantiated ENABLED or \\cdot"

(* Whether the selectors that follow the name of a definition name all of it. *)
let is_whole = function
  | [] | [Sel_down] -> true
  | _ -> false

(* TLAPM has replaced a call `Op(e1, ..., en)` by the body of `Op`, because `Op`
is a `LAMBDA`, or because the call is in a module that is instantiated and `Op`
contains `ENABLED` or `\cdot`.  A subexpression name that leads into the call
must name the arguments, which are not known anymore. *)
let expanded_call_error e what =
  let msg = Printf.sprintf
      "%s leads into a call of an operator that TLAPM has replaced by its \
       definition: the operator is a LAMBDA, or it contains \
       ENABLED or \\cdot and its module is instantiated. TLAPM does not \
       support this subexpression name." what in
  Errors.warning := true ;
  Errors.set e msg ;
  Util.eprintf ~at:e "%s" msg ;
  failwith "Expr.Deref: subexpression of an expanded call"

(* The selectors `sels` applied to `e`, under the definitions `ds`: fails if
they read the body of an operator instead of the arguments of its call. *)
let check_expanded_call e sels =
  let same = Option.default [] (query e expanded_call) in
  match sels with
  | _ when not (has e expanded_call) -> ()
  | Sel_num n :: _ when List.mem n same -> ()
  | Sel_left :: _ when List.mem 1 same -> ()
  | Sel_right :: _ when List.mem 2 same -> ()
  | [] | [Sel_down] -> ()
  | Sel_down :: (Sel_num _ | Sel_left | Sel_right | Sel_inst _ | Sel_at
                 | Sel_down) :: _ -> ()  (* checked for the next selector *)
  | Sel_num n :: _ ->
      expanded_call_error e (Printf.sprintf "The selector !%d" n)
  | Sel_left :: _ -> expanded_call_error e "The selector !<<"
  | Sel_right :: _ -> expanded_call_error e "The selector !>>"
  | (Sel_lab (l, _) :: _ | Sel_down :: Sel_lab (l, _) :: _) ->
      expanded_call_error e ("The name " ^ l)
  | (Sel_inst _ | Sel_at) :: _ ->
      expanded_call_error e "The instantiation of a bound identifier"

(* The parts of `e` with the label `l`, each with what is declared around it and
the parameters of the label. *)
let find_label e l =
  let found = ref [] in
  let scanner = object (self : 'self)
    inherit [string] Visit.iter as super
    method expr (l, cx as scx) e =
      (* The label cannot be named in `e`. *)
      let within error =
        let before = !found in
        super#expr scx e ;
        if !found <> [] && before = [] then error e ("The label " ^ l) ;
        found := before in
      match e.core with
      | Parens (e, {core = Xlabel (ll, llargs)}) ->
          if l = ll then found := (cx, e, llargs) :: !found
      | _ when E_wrapper.is_wrapper e ->
          within instantiated_action_operator_error
      | _ when has e expanded_call ->
          (* The label can be in an argument or in the body. *)
          within expanded_call_error
      | _ ->
          super#expr scx e
    (* A label in a definition of a `LET` belongs to that definition:
    `D!:!op!lab` names it, `D!lab` does not. *)
    method defn scx df = Visit.adj scx (Defn (df, User, Visible, Local) @@ df)
    method sequent (l, cx as scx) sq = match Deque.front (sq.context) with
      | None ->
          self#expr scx sq.active ;
          scx
      | Some ({core = Fact (e, _, _)} as h, sqcx) ->
          self#expr scx e ;
          let cx = Deque.snoc cx h in
          self#sequent (l, cx) { sq with context = sqcx }
      | Some _ ->
          (* no visible labels underneath declarations or definitions *)
          scx
  end in
  scanner#expr (l, Deque.empty) e ;
  List.rev !found

let recx cx ds fmt =
  let hs = List.map begin
    fun df -> Defn (df, User, Visible, Export) @@ df
  end ds in
  let cx = Deque.append_list cx hs in
  fmt (cx, Ctx.dot)

exception Bad_index

(* The subexpression that the selectors `sels` name is `e`, under the
definitions `ds`, under the parameters `vss`. The arguments of the selectors
are in the context of `e`; they do not mention `vss` or `ds`. *)
let rec deref ~islab cx (vss, ds, e) sels =
  let orig_e = e in
  match sels with
    | [] ->
        let e = match ds with
          | [] -> e
          | _ -> Let (ds, e) @@ e
        in
        let e = match vss with
          | [] -> e
          | _ -> Lambda (vss, e) @@ e
        in
        assign (clean e) atomic ()
    | _ when has e atomic ->
        Errors.warning := true;
        Errors.set orig_e ("Expression has no subexpressions");
        Util.eprintf ~at:orig_e "Expression has no subexpressions" ;
        badexp
    | sel :: sels ->
        let e = if islab then e else paren_clean e in
        check_expanded_call e (sel :: sels) ;
        let (nvss, nds, e, sels, islab) = match sel with
          | Sel_down -> begin match e.core, sels with
              | Let _, (Sel_lab (opname, opargs) :: sels) when islab ->
                  let (nvss, nds, e) = deref_letop ~whole:(is_whole sels)
                    cx (List.length ds, e) opname opargs in
                  (nvss, nds, e, sels, true)
              | _ when islab ->
                  (* e is the body of an opdef *)
                  ([], [], e, sels, false)
              | _ ->
                  recx cx ds begin fun cx ->
                    Errors.warning := true;
                    Errors.set e ("!: is forbidden for this expression.\n");
                     (* ((pp_print_expr cx ????? e)));*)
                    Util.eprintf ~at:orig_e
                      "!: is forbidden for this expression:@\n%a"
                      (pp_print_expr cx) e ;
                    failwith "Expr.Deref.deref: !:"
                  end
            end
          | Sel_num n ->
              let (nds, e) = try deref_num cx ([], e) n
              with Bad_index ->
                Errors.warning := true;
                Errors.set orig_e (Printf.sprintf "Cannot resolve !%d" n);
                Util.eprintf ~at:orig_e "Cannot resolve !%d" n ;
                failwith "Expr.Deref.deref_num"
              in
              ([], nds, e, sels, false)
          | Sel_left ->
              let (nds, e) = try deref_num cx ([], e) 1
              with Bad_index ->
                Errors.warning := true;
                Errors.set orig_e "Cannot resolve !<<";
                Util.eprintf ~at:orig_e "Cannot resolve !<<" ;
                failwith "Expr.Deref.deref_num"
              in
              ([], nds, e, sels, false)
          | Sel_right ->
              let (nds, e) = try deref_num cx ([], e) 2
              with Bad_index ->
                Errors.warning := true;
                Errors.set orig_e "Cannot resolve !>>";
                Util.eprintf ~at:orig_e "Cannot resolve !>>" ;
                  failwith "Expr.Deref.deref_num"
              in
              ([], nds, e, sels, false)
          | Sel_inst args ->
              let e = deref_inst cx e args in
              ([], [], e, sels, false)
          | Sel_lab (l, args) -> begin
              match e.core with
                | Let _ when not islab ->
                    let (nvss, nds, e) = deref_letop ~whole:(is_whole sels)
                      cx (List.length ds, e) l args in
                    (nvss, nds, e, sels, true)
                | _ ->
                    let (nvss, nds, e) = deref_label cx (List.length ds, e) l args in
                    (nvss, nds, e, sels, true)
            end
          | Sel_at ->
              let (nvss, e) = deref_at cx (List.length ds, e) in
              (nvss, [], e, sels, false)
        in
        (* the new parameters are declared between `vss` and `ds` *)
        let nparams = List.length nvss in
        let (_, ds) = app_defns (shift nparams) ds in
        let sels = List.map
            (app_sel (shift (nparams + List.length nds))) sels in
        deref ~islab:islab cx (vss @ nvss, ds @ nds, e) sels

and deref_letop ~whole cx (dslen, e) l args = match e.core with
  | Let (lds, _) ->
      let rec find_def prefix = function
        | [] ->
            Errors.warning := true;
            Errors.set e (Printf.sprintf "no definition of operator %s" l);
            Util.eprintf ~at:e "no definition of operator %s" l ;
            failwith "Expr.Deref.deref_letop"
        | ld :: lds -> begin match ld.core with
            | Operator (nm, op) when nm.core = l -> begin
                (* The definition of a recursive function mentions itself:
                its name is then the last one that `prefix` declares. A
                proof can use the definition itself only as a `CHOOSE`. *)
                let (prefix, op) = match op.core with
                  | Choose (_, None, {core = Apply (_, [_ ; fcn])})
                      when has op recursive_function && not whole -> (ld :: prefix, fcn)
                  | _ -> (prefix, op) in
                let op = match op.core with
                  | Lambda (vss, e) ->
                      let vsslen = List.length vss in
                      let largs = List.mapi (fun n (v, _) -> (v, vsslen - n)) vss in
                      let e = Parens (e, Xlabel (l, largs) @@ nm) @@ e in
                      Lambda (vss, e) @@ op
                  | _ ->
                      Parens (op, Xlabel (l, []) @@ nm) @@ op
                in
                (* `expanded_call` is about the definition, not about the `LET`. *)
                Let (List.rev prefix, op) @@ remove op expanded_call
              end
            | _ ->
                find_def (ld :: prefix) lds
          end
      in
      let se = find_def [] lds in
      deref_label cx (dslen, se) l args
  | _ ->
      Errors.warning := true;
      Errors.set e  "not a LET expression";
      Util.eprintf ~at:e "not a LET expression" ;
      failwith "Expr.Deref.deref_letop"

and deref_num cx (ds, e) n =
  assert (n > 0) ;
  if E_wrapper.is_wrapper e then
    instantiated_action_operator_error e
      (Printf.sprintf "The subexpression selector !%d" n) ;
  let check_lteq k = if n > k then raise Bad_index in
  let (ds, se) = match e.core with
    | Sequent sq -> begin
        check_lteq (Deque.size sq.context + 1) ;
        let rec spin k hs = begin
          match Deque.front hs with
            | None -> (k, sq.active)
            | Some (h, hs) -> begin
                match h.core with
                  | Fact (f, _, _) ->
                      if k + 1 = n then (k, f)
                      else
                        spin (k + 1) hs
                  | _ ->
                      if k + 1 = n then begin
                        Errors.warning := true;
                        Errors.set e  "subexpression reference does not resolve to an expression";
                        Util.eprintf ~at:e "subexpression reference does not resolve to an expression" ;
                        failwith "Expr.Deref.deref_num"
                      end else
                        spin (k + 1) hs
              end
        end in
        let (k, se) = spin 0 sq.context in
        if mentions_last k se then begin
          Errors.warning := true;
          Errors.set e (
            "Subexpression of ASSUME/PROVE uses identifiers declared " ^
            "therein\n\nTlapm does not handle yet such subexpression namings.");
          Util.eprintf ~at:e "%s" (
            "subexpression of ASSUME/PROVE uses identifiers declared therein" ^
            "\nTlapm does not handle yet such subexpression namings.");
          failwith "Expr.Deref.deref_num"
        end else (ds, app_expr (shift (- k)) se)
      end
    | Apply (op, args) ->
        begin match E_tla_norm.expanded_fairness e with
        | None ->
            let args = List.filter
                (fun arg -> not (has arg instance_argument)) args in
            check_lteq (List.length args) ;
            (ds, List.nth args (n - 1))
        | Some (Some (v, a)) ->
            (* `WF_v(A)` or `SF_v(A)` in an instantiated module *)
            check_lteq 2 ;
            (ds, if n = 1 then v else a)
        | Some None -> raise Bad_index
        end
    | With (e, t) ->
        deref_num cx (ds, e) n
    | If (e, f, g) ->
        check_lteq 3 ;
        (ds, if n = 1 then e else if n = 2 then f else g)
    | List (_, es) | SetEnum es | Product es | Tuple es ->
        check_lteq (List.length es) ;
        (ds, List.nth es (n - 1))
    | Let (lds, e) ->
        check_lteq 1 ;
        (ds @ lds, e)
    | Quant (_, bs, _) | SetOf (_, bs) | Fcn (bs, _) ->
        let doms = List.filter_map begin function
          | (_, _, Domain d) -> Some d
          | _ -> None
        end bs in
        check_lteq (List.length doms) ;
        (ds, List.nth doms (n - 1))
    | Choose (_, Some dom, _) | SetSt (_, dom, _) ->
        check_lteq 1 ;
        (ds, dom)
    | Arrow (e, f) ->
        check_lteq 2 ;
        (ds, if n = 1 then e else f)
    | FcnApp (f, args) ->
        check_lteq 2 ;
        let se = if n = 1 then f else match args with
          | [arg] -> arg
          | _ -> Tuple args @@ e
        in
        (ds, se)
    | Rect fs | Record fs ->
        check_lteq (List.length fs) ;
        (ds, snd (List.nth fs (n - 1)))
    | Dot (e, f) ->
        check_lteq 2 ;
        (ds, if n = 1 then e else String f @@ e)
    | Except (f, _) ->
        check_lteq 1 ;
        (ds, if has e E_elab.next_update then
               (* D!1 is the function in front of the first update *)
               snd (deref_num cx (ds, f) 1)
             else f)
    | Tsub (q, a, v) ->
        (* `[][A]_v` is `[]` applied to `[A]_v` *)
        check_lteq 1 ;
        (ds, Sub (q, a, v) @@ e)
    | Sub (_, e, f) | Fair (_, e, f) ->
        check_lteq 2 ;
        (ds, if n = 1 then e else f)
    | Case (arms, oth) ->
        let pairs = List.fold_right begin
          fun (p, e) es ->
            (Tuple [p ; e] @@ e) :: es
        end arms begin match oth with
          | None -> []
          | Some e -> [Tuple [badexp ; e] @@ e]
        end in
        check_lteq (List.length pairs) ;
        (ds, List.nth pairs (n - 1))
    | _ ->
        Errors.warning := true;
        Errors.set e  "Expression has no subexpressions";
        Util.eprintf ~at:e "Expression has no subexpressions" ;
        failwith "Expr.Deref.deref_num"
  in
  if is_badexp se then begin
    Errors.warning := true;
    Errors.set e  (Printf.sprintf "Cannot resolve subexpression reference !%d" n);
    Util.eprintf ~at:e "Cannot resolve subexpression reference !%d" n ;
    failwith "Expr.Deref.deref_num"
  end ;
  (ds, se)

and deref_inst cx e args =  match e.core with
  | ( Quant (_, bs, e)
    | Fcn (bs, e)
    | SetOf (e, bs)
    ) when List.length bs = List.length args ->
      let sub = List.fold_left begin
        fun sub arg -> scons (assign arg atomic ()) sub
      end (shift 0) args in
      app_expr sub e
  | ( Fcn (bs, _)
    | Quant (_, bs, _)
    | SetOf (_, bs)
    ) ->
      let bl = List.length bs in
      let al = List.length args in
     Errors.warning := true;
     Errors.set e  (Printf.sprintf "Arity mismatch in subexpression instance.@\nExpected %d argument%s, but found%s %d."
                      bl (if bl = 1 then "" else "s")
                      (if al < bl then " only" else "") al);
        Util.eprintf ~at:e
        "Arity mismatch in subexpression instance.@\nExpected %d argument%s, but found%s %d."
        bl (if bl = 1 then "" else "s")
        (if al < bl then " only" else "") al ;
      failwith "Expr.Deref.deref_inst"
  | Tquant (q, vs, qe) ->
      let bs = E_t.bounds_of_variables vs in
      let e = Quant (q, bs, qe) @@ e in
      deref_inst cx e args
  | Lambda (vss, le) ->
      let bs = E_t.bounds_of_parameters vss in
      let e = Quant (Forall, bs, le) @@ e in
      deref_inst cx e args
  | ( SetSt (_, _, bod)
    | Choose (_, _, bod) ) -> begin match args with
      | [arg] -> app_expr (scons (assign arg atomic ()) (shift 0)) bod
                        (* was shift 1 -> resolves tlapm bug 18 Oct 2010 #1 *)
      | _ ->
          Errors.warning := true;
          Errors.set e  (Printf.sprintf  "Arity mismatch in subexpression instance.@\nExpected 1 argument, but found %d."
                           (List.length args));
          Util.eprintf ~at:e
            "Arity mismatch in subexpression instance.@\nExpected 1 argument, but found %d."
            (List.length args) ;
          failwith "Expr.Deref.deref_inst"
    end
  | _ ->
      Errors.warning := true;
      Errors.set e  "Cannot instantiate non-binding expression";
      Util.eprintf ~at:e "Cannot instantiate non-binding expression" ;
      failwith "Expr.Deref.deref_inst"

(* Declares `n` parameters outside the last `dslen` definitions of the context
of `e`. *)
and declare_params dslen n e = app_expr (bumpn dslen (shift n)) e

(* These parameters, the first one first. *)
and params ~at dslen n = List.init n (fun k -> Ix (dslen + n - k) @@ at)

and deref_at cx (dslen, e) =
  let vss = match e.core with
    | ( Quant (_, bs, qe)
      | Fcn (bs, qe)
      | SetOf (qe, bs)
      ) ->
        let hs = Visit.hyps_of_bounds bs in
        let first_two hyp =
            match hyp.core with
            | Fresh (a, b, _, _) -> (a, b)
            | _ -> assert false in
        List.map first_two hs
    | Tquant (_, vs, _) ->
        List.map (fun v -> (v, Shape_expr)) vs
    | Lambda (vss, _) ->
        vss
    | ( SetSt (h, _, qe)
      | Choose (h, _, qe)
      ) ->
        [(h, Shape_expr)]
    | _ ->
       Errors.warning := true;
        Errors.set e  "Cannot abstract over bound variables in a non-binding expression";
       Util.eprintf ~at:e "Cannot abstract over bound variables in a non-binding expression" ;
        failwith "Expr.Deref.deref_at"
  in
  let vsslen = List.length vss in
  let e = declare_params dslen vsslen e in
  let e = deref_inst cx e (params ~at:e dslen vsslen) in
  (vss, e)

and deref_label cx (dslen, e) l largs =
  let refuse msg =
    Errors.warning := true;
    Errors.set e msg;
    Util.eprintf ~at:e "%s" msg ;
    failwith "Expr.Deref.deref_label" in
  match find_label e l with
    | [] -> refuse (Printf.sprintf "Could not find label %s" l)
    | _ :: _ :: _ ->
        refuse (Printf.sprintf "The label %s occurs more than once" l)
    | [lcx, e, lpi] ->
        if List.length lpi <> List.length largs && largs <> [] then begin
          Errors.warning := true;
          Errors.set e  (Printf.sprintf "Expected %d argument%s for labelled reference !%s, but found %d"
                            (List.length lpi) (if lpi = [] then "s" else if List.tl lpi = [] then "" else "s") l
                            (List.length largs));
          Util.eprintf ~at:e "Expected %d argument%s for labelled reference !%s, but found %d"
            (List.length lpi) (if lpi = [] then "s" else if List.tl lpi = [] then "" else "s") l
            (List.length largs) ;
          failwith "Expr.Deref.deref_lsub"
        end ;
        (* `lcx` contains what is declared around the label in `e`. A label
        must list the bound identifiers among it. *)
        Deque.iter begin fun pos hyp ->
          let index = Deque.size lcx - pos in
          match hyp.core with
          | (Fresh (v, _, _, _) | Flex v)
            when not (List.exists (fun (_, n) -> n = index) lpi) ->
              Errors.warning := true;
              let msg = Printf.sprintf
                  "Label %s must contain the identifier `%s' as parameter"
                  l v.core in
              Errors.set e msg;
              Util.eprintf ~at:e "%s" msg ;
              failwith "Expr.Deref.deref_label"
          | _ -> ()
        end lcx ;
        let vss =
          if largs = [] then List.map (fun (v, n) ->
              match Deque.nth ~backwards:true lcx (n - 1) with
              | Some {core = Fresh (_, shp, _, _)} -> (v, shp)
              | _ -> (v, Shape_expr)) lpi
          else [] in
        let vsslen = List.length vss in
        let largs =
          if largs = [] then params ~at:e dslen vsslen else largs in
        let largs = List.map2 (fun (_, n) larg ->
            (n, assign larg atomic ())) lpi largs in
        (* Moves `e` out of `lcx`: `sub` is applied to what is in the scope of
        the `pos` first elements of `lcx`, of which the definitions remain.
        The arguments of the label replace the bound identifiers. *)
        let sub = bumpn dslen (shift vsslen) in
        let (_, sub, ds) = Deque.fold_left begin fun (pos, sub, ds) hyp ->
            let index = Deque.size lcx - pos in
            let (sub, ds) = match hyp.core with
              | Defn (df, _, _, _) ->
                  (bumpn 1 sub, app_defn sub df :: ds)
              | Fresh _ | Flex _ ->
                  let larg = List.assoc index largs in
                  (scons (app_expr (shift (List.length ds)) larg) sub, ds)
              | Fact _ | FreshTuply _ ->
                  (* not mentioned *)
                  (scons badexp sub, ds) in
            (pos + 1, sub, ds)
          end (0, sub, []) lcx in
        (vss, List.rev ds, app_expr sub e)

let resolve_bang cx ~name op opargs sels =
  let op = if is_whole sels then op else function_of_definition ~name op in
  match opargs with
  | [] -> begin match op.core with
      | Lambda _ ->
          let (vss, e) = deref_at cx (0, op) in
          deref ~islab:true cx (vss, [], e) sels
      | _ ->
          deref ~islab:true cx ([], [], op) sels
    end
  | _ ->
      let e = deref_inst cx op opargs in
      deref ~islab:true cx ([], [], e) sels
