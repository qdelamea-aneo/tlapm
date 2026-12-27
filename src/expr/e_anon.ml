(* Conversion of identifiers to De Bruijn indices.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Property
open E_t
open E_subst

module Elab = E_elab
module Visit = E_visit
module Deref = E_deref
module Eq = E_eq


let ( |> ) x f = f x


(* see also `Expr.T.hyp_name` *)
let hyp_is_named what h = match h.core with
    | Fresh (nm, _, _, _)
    | Flex nm
    | Defn ({core =
              Operator (nm, _)
            | Instance (nm, _)
            | Bpragma(nm,_,_)
            | Recursive (nm, _)},
            _, _, _) ->
        nm.core = what
    | Fact (_, _, _) -> false
    | FreshTuply _ -> assert false  (* unexpected
        case *)


let anon_apply index op args =
    let ix = Ix index @@ op in
    match args with
    | [] -> ix
    | _ -> Apply (ix, args) @@ op


let standard_form
        ~cx ~index ~wd op args =
    match wd with
    | Builtin ->
        let ix = app_expr
            (shift index) op in
        let e = match args with
        | [] -> ix.core
        | _ -> normalize ~cx:cx ix args in
        mark_call ix args (e @@ op)
    | _ ->
        anon_apply index op args


(* Shift by one the identifiers of `e` that are indices and that are not bound
in `e`. In contrast to `E_subst.app_expr (shift 1)`, the expression can contain
constructs that have not been normalized yet. *)
let shift_free_indices e =
  let visitor = object
    inherit [unit] Visit.map as super
    method expr (((), cx) as scx) e = match e.core with
      | Ix n when n > Deque.size cx -> Ix (n + 1) @@ e
      | _ -> super#expr scx e
  end in
  visitor#expr ((), Deque.empty) e


let declaration : int pfuncs = Property.make "Expr.Anon.declaration"


(* Whether the name `e` can mean what `hyp` declares. *)
let check_declaration e hyp =
    let name = match hyp.core with
        | Fresh (nm, _, _, _) | Flex nm
        | Defn ({core = Operator (nm, _) | Instance (nm, _)
            | Bpragma (nm, _, _) | Recursive (nm, _)}, _, _, _) -> Some nm
        | Fact _ | FreshTuply _ -> None in
    match query e declaration, Option.bind name (fun nm ->
            query nm declaration) with
    | Some n, Some m when n <> m ->
        Errors.err ~at:e
            "The identifier `%s' is not the one that has this name here.  \
             Either it is declared twice (SANY warns, and the name keeps its \
             first meaning), or a part of a definition or of a step that \
             mentions the other one is named here.  Please rename one of them."
            (match e.core with Opaque name -> name | _ -> "");
        failwith "Expr.Anon: hidden identifier"
    | _ -> ()


(* On the name in a declaration made by `NEW`. *)
let declared_by_new : unit pfuncs = Property.make "Expr.Anon.declared_by_new"


(* SANY accepts the declaration `NEW x` in the scope of another `NEW x`, with a
warning, and `x` continues to mean the first one.  Here it would mean the
second one, which is another theorem. *)
let check_new nm = function
    | (_, {core = Fresh (earlier, _, _, _) | Flex earlier})
      when has earlier declared_by_new ->
        Errors.err ~at:nm
            "The identifier `%s' is declared by NEW in the scope of another \
             NEW with the same name.  Please rename one of them."
            nm.core ;
        failwith "Expr.Anon: NEW in the scope of the same name"
    | _ -> ()


class anon_sg = object (self: 'self)
  inherit [string list] Visit.map
        as super

  (* The name `nm` in a declaration made by `NEW` in the module as it is
  written. *)
  method declared_name cx at nm =
    Option.iter (check_new (nm.core @@ at)) (self#find_name cx nm.core) ;
    assign nm declared_by_new ()

  method find_name cx name =
    Deque.find ~backwards:true cx (hyp_is_named name)

  method expr scx e =
    match e.core with
    | Bang (
            {core=Apply (
                {core = Opaque op} as head,
                args)},
            sels) -> begin
        let sels = List.map
            (self#sel scx) sels in
        let args = List.map
            (self#expr scx) args in
        let scx = ([], snd scx) in
        (* check the operator without the
        "use <1>1 in proof of <1>1" warning *)
        let rec check
                (pfx, pargs)
                sels
                is_inst =
            begin
            let hyp = self#find_name (snd scx) pfx in
            Option.iter (fun (_, hyp) ->
                check_declaration head hyp) hyp;
            match hyp with
            | None -> begin
                match sels with
                | Sel_lab (sfx, sargs) :: sels ->
                    let sargs = List.map
                        (self#expr scx) sargs in
                    check
                        (pfx ^ "!" ^ sfx,
                         pargs @ sargs)
                        sels true
                (* a enlever *)
                | (Sel_num n) :: sels ->
                    Util.eprintf ~at:e
                        "Operator \"%s\" not found" pfx;
                    Errors.set
                        e (Printf.sprintf
                            "Operator \"%s\" not found" pfx);
                    failwith "Expr.Anon: 1NUM"
                | (Sel_down) :: sels ->
                    Util.eprintf ~at:e
                        "Operator \"%s\" not found" pfx;
                    Errors.set
                        e (Printf.sprintf
                            "Operator \"%s\" not found" pfx);
                    failwith "Expr.Anon: 1DOWN"
                | (Sel_at) :: sels ->
                    Util.eprintf ~at:e
                        "Operator \"%s\" not found" pfx;
                    Errors.set
                        e (Printf.sprintf
                            "Operator \"%s\" not found" pfx);
                    failwith "Expr.Anon: 1AT"
                | (Sel_inst _) :: sels ->
                    Util.eprintf ~at:e
                        "Operator \"%s\" not found" pfx;
                    Errors.set
                        e (Printf.sprintf
                            "Operator \"%s\" not found" pfx);
                    failwith "Expr.Anon: 1INST"
                | [] ->
                    Errors.set
                        e (Printf.sprintf
                            "Operator \"%s\" not found" pfx);
                    failwith "Expr.Anon: 1EMPTY"
                | _ ->
                    Util.eprintf ~at:e
                        "Operator \"%s\" not found" pfx;
                    Errors.set
                        e (Printf.sprintf
                            "Operator \"%s\" not found" pfx);
                    failwith "Expr.Anon: 1"
              end
            | Some (dep,
                    ({core=Defn ({core=(
                        Operator (_, op)
                        | Bpragma (_, op, _)
                    )}, wd, _, _)})) ->
                begin match sels with
                  | [] when is_inst -> begin
                      let ix = Ix (dep + 1) @@ e in
                      match pargs with
                        | [] -> ix
                        | pargs ->
                            standard_form ~cx:(snd scx) ~index:(dep + 1) ~wd:wd
                              (op.core @@ e) pargs
                    end
                  | _ -> begin
                      let op = app_expr (shift (dep + 1)) op in
                      let op = Util.set_locus op (Util.get_locus e) in
                      let name = match wd with
                        | Builtin -> op
                        | _ -> Ix (dep + 1) @@ e in
                      let se = Deref.resolve_bang (snd scx) ~name op pargs sels in
                      if Deref.is_badexp se then begin
                        Util.eprintf ~at:e "Could not resolve subexpression reference" ;
                        Errors.set e (Printf.sprintf "Could not resolve subexpression reference");
                        failwith "Expr.Anon: 2"
                      end ;
                      Util.set_locus se (Util.get_locus e)
                    end
                end
            | Some _ ->
                let cx = snd scx in
                let expr_str = E_fmt.string_of_expr cx e in
                Util.eprintf ~at:e "%s"
                    ("invalid subexpression reference in:  " ^ expr_str) ;
                 Errors.set e (Printf.sprintf "invalid subexpression reference");
                 failwith "Expr.Anon: 3"
        end in
        check (op, args) sels false
      end
    | Bang (b, sels) ->
        self#expr scx (Bang (Apply (b, []) @@ b, sels) @@ e)
    | Apply (op, args) when E_wrapper.is_wrapper e ->
        (* The operator stands for no declaration or definition, whatever the
        context contains: only its arguments are anonymized. *)
        Apply (op, List.map (self#expr scx) args) @@ e
    | Apply ({core = Opaque name} as op, args) ->
      begin
        if List.mem name (fst scx) then
            begin
                Errors.err ~at:e
                    "Warning: %s does not introduce any assumptions. \
                     It does not make sense to use it here.\n" name;
                Internal (Builtin.TRUE) @@ e
            end
        else
            begin
                let args = List.map (self#expr scx) args in
                let cx = snd scx in
                let pair = self#find_name cx name in
                Option.iter (fun (_, hyp) ->
                    check_declaration op hyp) pair;
                match pair with  (* Replace operator application with the
                    de Bruijn index of the operator.
                    Defined operators are not expanded. *)

                    (* defined or builtin operator *)
                    | Some (depth, {core=Defn (defn, wd, _, _)}) ->
                        begin
                        match defn.core with
                        | Operator (_, op) ->
                            let cx = snd scx in
                            (* An increment by 1 is needed
                            to convert the 0-based depth to
                            a 1-based De Bruijn index.
                            *)
                            let index = depth + 1 in
                            let op = op.core @@ e $$ defn in
                            (* does not expand defined operators *)
                            standard_form
                                ~cx:cx ~index:index ~wd:wd op args
                        | Instance _
                        | Bpragma _ ->
                            let index = depth + 1 in
                            let op = e $$ defn in
                            anon_apply index op args
                        | Recursive _ ->
                            Errors.set defn "Recursive operators not supported by TLAPS";
                            failwith "Expr.Anon: Recursive"
                        end
                    (* declared operator *)
                    | Some (depth, ({core=Fresh _} as decl)) ->
                        let index = depth + 1 in
                        let op = e $$ decl in
                        anon_apply index op args
                    | Some (depth, ({core=Flex _} as decl)) ->
                        assert ((List.length args) = 0);
                        let index = depth + 1 in
                        let op = e $$ decl in
                        Ix index @@ op
                    (* unexpected cases *)
                    | Some (_, {core=Fact _ | FreshTuply _}) ->
                        assert false
                    | None ->
                         (* TODO? allow builtin operators here ?
                         possibly passing a context with builtin operators
                         present as the starting context. *)
                         Util.eprintf ~at:e "Operator \"%s\" not found" name ;
                         Errors.set e (Printf.sprintf "Operator \"%s\" not found" name);
                         failwith "Expr.Anon: 4"
            end
      end
    | Opaque _ -> self#expr scx (Apply (e, []) @@ e)
    | Lambda _ when has e by_name ->
        self#expr scx (remove e by_name)
        (* remove parentheses that appear in the source text *)
    | Parens (e, {core = Syntax}) -> self#expr scx e
    | _ -> super#expr scx e

  method hyp scx h = match h.core with
    | Fact (e, vis, NotSet) ->
      let adj (s, cx) h =
        (s, Deque.snoc cx h) in
        let e = self#expr scx e in
        let h = Fact (e, vis, E_temporal_props.compute_time (snd scx) e) @@ h in
        (adj scx h, h)
    | Fact (e, vis, ts) ->
      let adj (s, cx) h =
        (s, Deque.snoc cx h) in
        let e = self#expr scx e in
        let h = Fact (e, vis, ts) @@ h in
        (adj scx h, h)
    | Fresh (nm, _, _, _) | Flex nm ->
        let nm = self#declared_name (snd scx) h nm in
        let h = match h.core with
          | Fresh (_, shp, kind, dom) -> Fresh (nm, shp, kind, dom) @@ h
          | _ -> Flex nm @@ h in
        super#hyp scx h
    | _ -> super#hyp scx h

  method pform scx pf = match pf.core with
    | Nlabel (l, ns) ->
        let xs = List.map begin
          fun n -> match self#find_name (snd scx) n.core with
            | None ->
                Util.eprintf ~at:pf "Identifier \"%s\" in label parameters not found" n.core ;
                Errors.set pf (Printf.sprintf "Identifier \"%s\" in label parameters not found" n.core);
              failwith "Expr.Anon"
            | Some (dep, _) ->
                (n, dep + 1)
        end ns in
        Xlabel (l, xs) @@ pf
    | _ -> super#pform scx pf

  method defn scx df = match df.core with
    | Operator (nm, op) ->
        let op = match op.core with
          | Fcn _ ->
              (* The declaration of `nm` is new to the identifiers of `op`
              that are indices already: this method is applied again to
              expressions of an instantiated module. *)
              let op = shift_free_indices op in
              let nscx = Visit.adj scx (Fresh (nm, Shape_expr, Constant, Unbounded) @@ nm) in
              let op = self#expr nscx op in
              let mk x = { op with core = x } in
              let occurs op =
                let op' = (app_expr (scons (Opaque "%%%" |> mk) (shift 1)) op) in
                not (Eq.expr op' op)
              in
                if occurs op then begin
                    let e = Apply (Internal Builtin.Eq |> mk, [
                             Ix 1 |> mk ;
                             op
                           ]) |> mk in
                    let choose = E_t.From_hint.make_choose nm e in
                    assign (choose.core |> mk) Deref.recursive_function ()
                    end
                else
                  app_expr (shift (-1)) op

          | _ ->
              self#expr scx op
        in
        Operator (nm, op) @@ df
    | _ ->
        super#defn scx df
end


class anon = object (self : 'self)
  inherit anon_sg as super
  method expr scx e =
    E_levels.newcache (Elab.desugar self#expr super#expr scx e)
end


let anon = new anon


let anon_again = object
  inherit anon
  method declared_name _ _ nm = nm
end
