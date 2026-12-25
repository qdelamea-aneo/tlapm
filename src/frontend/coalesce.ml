(*
 * frontend/coalesce.ml
 *
 *
 * Copyright (C) 2013-2019  INRIA and Microsoft Corporation
 *)

open Ext
open Format
open Tla_parser
open Property

open Expr.T
open Expr.Subst

let dot = Ctx.dot


let string_to_hex s =
    (* Return hexadecimal digest of string `s`. *)
    Digest.to_hex (Digest.string s)


let shorter_string_to_hex s =
    (* Return 5-character hexadecimal digest of string `s`. *)
    String.sub (string_to_hex s) 0 5


let string_to_base32 s =
    (* Unpadded RFC 4648 base32 preserves all 128 MD5 bits in 26 characters.
       With the "h" prefix, the name fits LS4's 31-character limit. *)
    Base32.encode_string ~pad:false (Digest.string s)


(* {2 Names of coalesced expressions}

A coalesced expression is replaced by a symbol, possibly applied to arguments.
Two expressions may be replaced by the same symbol only if they have the same
meaning, for all values of the arguments. The name of the symbol is therefore
the digest of a serialisation of the expression that is independent of the
printed form of the expression (see issues #310 and #376):

- A variable that is bound inside the expression is written as its de Bruijn
  index. So alpha-equivalent expressions get the same symbol, and a bound
  variable cannot be confused with a declaration of the context.

- A constant of the context (a `Fresh` of kind `Constant`, with or without
  parameters) is written as a hole, and becomes an argument of the symbol.
  This is correct because the meaning of the expression is a function of the
  values of its rigid variables and constant operators. The holes and the
  arguments are produced by the same traversal, hence they cannot disagree.

- Any other declaration of the context (a flexible variable, a declared
  STATE, ACTION or TEMPORAL operator, a definition) is part of the identity
  of the symbol, and is written as the name of the declaration. It must not be an argument: with `x = y` for flexible `x` and
  `y`, first-order reasoning would otherwise derive `[](x = 1) <=> [](y = 1)`.
  The front-ends give different names to different declarations
  (`unique_hyp_name`).

With `closed = true` (propositional temporal logic, where symbols take no
arguments), the constants of the context are also part of the identity.
*)
type key = {
    buf: Buffer.t;
    closed: bool;
    mutable args: expr list;
        (* the arguments of the symbol, in reverse order *)
    mutable deps: int list;
        (* the declarations that are part of the identity of the symbol, as
        positions counted from the front of the context *)
}


let new_key ~closed =
    {buf=Buffer.create 64; closed=closed; args=[]; deps=[]}


let key_name key =
    "h" ^ string_to_base32 (Buffer.contents key.buf)


let add key s = Buffer.add_string key.buf s


(* Strings are prefixed by their length, to keep the serialisation
injective whatever characters they contain. *)
let add_string key s =
    Printf.bprintf key.buf " %d:%s" (String.length s) s


let add_hole key arg =
    add key "(_)";
    key.args <- arg :: key.args


(* An expression that is not serialised gets a symbol of its own. *)
let add_unique =
    let count = ref 0 in
    fun key ->
        incr count;
        Printf.bprintf key.buf "(? %d)" !count


let shape_to_string = function
    | Shape_expr -> "0"
    | Shape_op n -> string_of_int n


let kind_to_string = function
    | Constant -> "C"
    | State -> "S"
    | Action -> "A"
    | Temporal -> "T"
    | Unknown -> "U"


let visibility_tag = function
    | Visible -> "v"
    | Hidden -> "h"


let rec add_expr key cx depth e =
    (* Serialise the expression `e`, which occurs below `depth` binders of
    the expression that is coalesced in the context `cx`. *)
    let sub depth e = add key " "; add_expr key cx depth e in
    let node tag children = add key "("; add key tag; children (); add key ")" in
    let nary tag es = node tag (fun () -> List.iter (sub depth) es) in
    let bounds bs =
        (* the domains are outside the scope of the bounds *)
        let bound (_, kind, dom) =
            add key " [";
            add key (kind_to_string kind);
            begin match dom with
            | No_domain -> ()
            | Ditto -> add key " ="
            | Domain dom -> sub depth dom
            end;
            add key "]" in
        List.iter bound bs;
        depth + List.length bs in
    match e.core with
    | Ix n when n <= depth ->
        Printf.bprintf key.buf "(b %d)" n
    | Ix n ->
        add_declared key cx (n - depth) e
    | Opaque s ->
        node "opaque" (fun () -> add_string key s)
    | Internal (Builtin.Box _) ->
        (* the argument of `Box` is not relevant to its meaning *)
        add key "(i Box)"
    | Internal b ->
        node "i " (fun () -> add key (Builtin.builtin_to_string b))
    | Lambda (vs, e) ->
        node "lambda" (fun () ->
            List.iter (fun (_, shp) ->
                add key " "; add key (shape_to_string shp)) vs;
            sub (depth + List.length vs) e)
    | Sequent sq ->
        node "sequent" (fun () ->
            let depth = Deque.fold_left (fun depth h ->
                add key " "; add_hyp key cx depth h; depth + 1)
                depth sq.context in
            sub depth sq.active)
    | Apply ({core=Internal Builtin.Unprimable}, [e])
            when Expr.Levels.has_level e && Expr.Levels.get_level e = 0 ->
        (* `Unprimable` marks the value of an expression in the current
        state, which is the value of the expression if it is constant. *)
        add_expr key cx depth e
    | Apply (op, args) ->
        nary "apply" (op :: args)
    | With (e, _)
    | Parens (e, _) ->
        add_expr key cx depth e
    | If (e, f, g) ->
        nary "if" [e; f; g]
    | List (q, es) ->
        nary (match q with And -> "and" | Or -> "or" | Refs -> "refs") es
    | Let (ds, e) ->
        node "let" (fun () ->
            let depth = List.fold_left (fun depth df ->
                add key " "; add_defn key cx depth df; depth + 1)
                depth ds in
            sub depth e)
    | Quant (q, bs, e) ->
        node (match q with Forall -> "forall" | Exists -> "exists")
            (fun () -> let depth = bounds bs in sub depth e)
    | Tquant (q, vs, e) ->
        node (match q with Forall -> "tforall" | Exists -> "texists")
            (fun () ->
                Printf.bprintf key.buf " %d" (List.length vs);
                sub (depth + List.length vs) e)
    | Choose (_, dom, e) ->
        node "choose" (fun () ->
            Option.iter (sub depth) dom;
            add key " :";
            sub (depth + 1) e)
    | SetSt (_, dom, e) ->
        node "setst" (fun () -> sub depth dom; sub (depth + 1) e)
    | SetOf (e, bs) ->
        node "setof" (fun () -> let depth = bounds bs in sub depth e)
    | SetEnum es -> nary "setenum" es
    | Product es -> nary "product" es
    | Tuple es -> nary "tuple" es
    | Fcn (bs, e) ->
        node "fcn" (fun () -> let depth = bounds bs in sub depth e)
    | FcnApp (f, es) -> nary "fcnapp" (f :: es)
    | Arrow (e, f) -> nary "arrow" [e; f]
    | Rect fs ->
        node "rect" (fun () ->
            List.iter (fun (f, e) -> add_string key f; sub depth e) fs)
    | Record fs ->
        node "record" (fun () ->
            List.iter (fun (f, e) -> add_string key f; sub depth e) fs)
    | Except (e, xs) ->
        node "except" (fun () ->
            sub depth e;
            List.iter (fun (trail, res) ->
                add key " (";
                List.iter (function
                    | Except_dot f -> add key " ."; add_string key f
                    | Except_apply e -> add key " !"; sub depth e) trail;
                add key " =";
                sub depth res;
                add key ")") xs)
    | Dot (e, f) ->
        node "dot" (fun () -> sub depth e; add_string key f)
    | Sub (Box, e, f) -> nary "sub-box" [e; f]
    | Sub (Dia, e, f) -> nary "sub-dia" [e; f]
    | Tsub (Box, e, f) -> nary "tsub-box" [e; f]
    | Tsub (Dia, e, f) -> nary "tsub-dia" [e; f]
    | Fair (Weak, e, f) -> nary "wf" [e; f]
    | Fair (Strong, e, f) -> nary "sf" [e; f]
    | Case (arms, other) ->
        node "case" (fun () ->
            List.iter (fun (e, f) ->
                add key " ("; sub depth e; sub depth f; add key ")") arms;
            Option.iter (fun e -> add key " other"; sub depth e) other)
    | String s ->
        node "string" (fun () -> add_string key s)
    | Num (m, n) ->
        node "num" (fun () -> add_string key m; add_string key n)
    | At b ->
        add key (if b then "(at 1)" else "(at 0)")
    | Bang _
    | QuantTuply _
    | ChooseTuply _
    | SetStTuply _
    | SetOfTuply _
    | FcnTuply _ ->
        add_unique key

and add_declared key cx n e =
    (* Serialise the occurrence `e` of the `n`-th declaration of `cx`. *)
    let hyp = get_val_from_id cx n in
    let identity kind name =
        add key "(";
        add key kind;
        add_string key name;
        add key ")";
        key.deps <- (Deque.size cx - n) :: key.deps in
    match hyp.core with
    | Fresh (_, _, Constant, _) when not key.closed ->
        add_hole key (Ix n @@ e)
    | Fresh (name, shp, kind, _) ->
        identity (kind_to_string kind ^ shape_to_string shp) name.core
    | Flex name ->
        identity "var" name.core
    | Defn ({core=Operator (name, _) | Recursive (name, _)
                | Instance (name, _) | Bpragma (name, _, _)}, _, _, _) ->
        identity "defn" name.core
    | Fact _
    | FreshTuply _ ->
        add_unique key

and add_defn key cx depth df =
    match df.core with
    | Operator (_, e) ->
        add key "(operator ";
        add_expr key cx depth e;
        add key ")"
    | Recursive (_, shp) ->
        add key "(recursive ";
        add key (shape_to_string shp);
        add key ")"
    | Instance _
    | Bpragma _ ->
        add_unique key

and add_hyp key cx depth h =
    (* The names of the declarations of a sequent are omitted, as those of
    other bound variables. *)
    match h.core with
    | Fresh (_, shp, kind, dom) ->
        add key "(new ";
        add key (kind_to_string kind);
        add key (shape_to_string shp);
        begin match dom with
        | Unbounded -> ()
        | Bounded (dom, vis) ->
            add key " ";
            add key (visibility_tag vis);
            add key " ";
            add_expr key cx depth dom
        end;
        add key ")"
    | Flex _ ->
        add key "(variable)"
    | Defn (df, _, vis, _) ->
        add key "(defn ";
        add key (visibility_tag vis);
        add key " ";
        add_defn key cx depth df;
        add key ")"
    | Fact (e, vis, time) ->
        add key "(fact ";
        add key (visibility_tag vis);
        add key (match time with
            | Now -> " now " | Always -> " always " | NotSet -> " notset ");
        add_expr key cx depth e;
        add key ")"
    | FreshTuply _ ->
        add_unique key


(* For PLTL, a symbol without arguments is enough: the expression is
abstracted as a propositional variable. *)
let coalesce cx e =
    let key = new_key ~closed:true in
    add_expr key cx 0 e;
    Opaque (key_name key) @@ e


let declarations cx e =
    (* The declarations of `cx` that occur in `e`, as positions counted
    from the front of `cx`. *)
    let key = new_key ~closed:true in
    add_expr key cx 0 e;
    key.deps


let may_refer_to cx e pos =
    (* Whether `e` may depend on the declaration at position `pos` of `cx`:
    the declaration occurs in `e`, or `e` uses a definition that is not
    constant, or a declared state, action or temporal operator, that is
    declared after position `pos`. What is declared before position `pos`
    does not depend on that declaration: a definition cannot mention it,
    and a declared operator stands for the expressions that can be written
    where it is declared.
    The body of the definition is not inspected: a result is
    stored under a fingerprint of the obligation, which has the level of a
    hidden definition but not its body. The fingerprint also tells the
    order of the declarations and definitions that this function
    compares (see `Backend.Fingerprints.fp_sequent`). *)
    List.exists (fun p ->
        p = pos
        || match Deque.nth cx p with
            | Some {core=Defn ({core=Operator (_, body)}, _, _, _)} ->
                p > pos
                && let body =
                    Expr.Levels.compute_level (Deque.first_n cx p) body in
                Expr.Levels.get_level body > 0
            | Some {core=Defn _} -> true
            | Some {core=Fresh (_, _, kind, _)} ->
                p > pos && kind <> Constant
            | _ -> false)
        (declarations cx e)


(* {2 Names of declarations}

The name of a declaration identifies the declaration in the names of
coalesced expressions (see above), in the symbol for a primed variable
(`coalesce_primed_var`), and in several places of the back-ends. Different
declarations of an obligation can have the same name, for example when a
fact `ASSUME NEW x PROVE ...` is used where another `x` is declared.
*)
type names = (string, unit) Hashtbl.t


let unique_name (names: names) name =
    (* Return `name`, or a variant of `name` if `name` is in `names`, and
    add the result to `names`. *)
    let rec variant i =
        let name = name ^ string_of_int i in
        if Hashtbl.mem names name then variant (i + 1) else name in
    let name = if Hashtbl.mem names name then variant 1 else name in
    Hashtbl.add names name ();
    name


let set_hyp_name h name =
    match h.core with
    | Fresh (nm, shp, kind, dom) ->
        Fresh (name @@ nm, shp, kind, dom) @@ h
    | Flex nm ->
        Flex (name @@ nm) @@ h
    | Defn ({core=Operator (nm, e)} as df, wd, vis, ex) ->
        Defn (Operator (name @@ nm, e) @@ df, wd, vis, ex) @@ h
    | Defn ({core=Recursive (nm, shp)} as df, wd, vis, ex) ->
        Defn (Recursive (name @@ nm, shp) @@ df, wd, vis, ex) @@ h
    | Defn ({core=Instance _ | Bpragma _}, _, _, _)
        (* instances have been expanded, and back-end pragmas are found
        by their name *)
    | Fact _
    | FreshTuply _ -> h


let unique_hyp_name names h =
    match h.core with
    | Fresh _ | Flex _ | Defn ({core=Operator _ | Recursive _}, _, _, _) ->
        set_hyp_name h (unique_name names (hyp_name h))
    | _ -> h


let level_to_kind level =
    match level with
    | 0 -> "CONSTANT"
    | 1 -> "STATE"
    | 2 -> "ACTION"
    | 3 -> "TEMPORAL"
    | _ -> assert false


(* If the constant `with_unique_identifiers` is `true`,
then include in the coalesced identifiers the location
of their definition in source code.
*)
let with_unique_identifiers: bool = false


let rename_with_loc cx e =
    (* Rename declared operators to include location information. *)
    let visitor = object (self)
        inherit [unit] Expr.Visit.map_rename as super

        method rename cx hyp name =
            let locus = shorter_string_to_hex (format_locus hyp) in
            let locus = if with_unique_identifiers then locus else "" in
            match hyp.core with
            | Fresh (nm, shp, kind, dom) ->
                let kind_str = match kind with
                    | Constant -> "CONSTANT"
                    | State -> "STATE"
                    | Action -> "ACTION"
                    | Temporal -> "TEMPORAL"
                    | Unknown -> "Unknown"
                    in
                let name = kind_str ^ "_" ^ nm.core ^ "_" ^ locus in
                let nm = name @@ nm in
                let h = Fresh (nm, shp, kind, dom) @@ hyp in
                (h, nm)
            | Flex var_name ->
                let str = "VARIABLE" ^ "_" ^ var_name.core ^ "_" ^ locus in
                let var_name = str @@ var_name in
                let h = Flex var_name @@ hyp in
                (h, name)
            | Defn (df, wd, vis, ex) ->
                let (core, name) = begin match df.core with
                    | Recursive (name, _) -> (df.core, name)
                    | Operator (nm, expr) ->
                        let expr = Expr.Levels.compute_level cx expr in
                        let level = Expr.Levels.get_level expr in
                        let kind_str = level_to_kind level in
                        let name = kind_str ^ "_" ^ nm.core ^ "_" ^ locus in
                        let nm = name @@ nm in
                        (Operator (nm, expr), nm)
                    | Instance (name, _) -> (df.core, name)
                    | Bpragma (name, _, _) -> (df.core, name)
                    end in
                let df = core @@ df in
                (* Same name for defined operators because `LET` definitions
                have been expanded. Definitions from only module scope remain.
                These definitions do not include multiple operators with the
                same identifier.
                *)
                let h = Defn (df, wd, vis, ex) @@ hyp in
                (h, name)
            | FreshTuply _
            | Fact _ ->
                assert false  (* unexpected cases *)
    end in
    visitor#expr ((), cx) e


let coalesce_primed_var cx index =
    (* Append `"#prime"` to the identifier name. *)
    let name =
        let hyp = get_val_from_id cx index in
        match hyp.core with
        | Fresh (name, _, _, _) -> name.core
        | Flex name -> name.core
        | _ -> failwith "Expecting variable or constant but got a Fact or Def"
        in
    Printf.sprintf "%s" (name ^ "#prime")


let indexed_args args =
    (* Combine each item in `args` with an index to form the list
    `[(n, args[0]); (n - 1, args[1]); ..; (1, args[n - 1])]`
    *)
    let n = List.length args in
    List.mapi (fun i x -> (n - i, x)) args


let has_free_parameter cx e =
    (* Whether `e` mentions a parameter of a `LAMBDA` that is outside `e`.
    The level of a parameter is 0, but the operator that the `LAMBDA` is an
    argument of can apply it to any expression, also to an action: with
    `Op(F(_)) == F(x')`, the value of `a` in `Op(LAMBDA a:  G(a))` is that of
    `x'`, and `G(a)` is `G(x')`. *)
    let root = Deque.size cx in
    let found = ref false in
    let visitor = object
        inherit [unit] Expr.Visit.iter as super
        method expr (((), cx) as scx) e =
            match e.core with
            | Ix n ->
                if Deque.size cx - n < root then
                    begin match (get_val_from_id cx n).core with
                    | Fresh (_, _, Unknown, _) -> found := true
                    | _ -> ()
                    end
            | _ -> if not !found then super#expr scx e
    end in
    visitor#expr ((), cx) e;
    !found


let is_non_leibniz_operator cx arg =
    (* Whether the argument `arg` is the name of an operator that need not be
    a function of the value of its argument. The first-order back-ends apply
    `\A c :  G(c) = H(c)` to conclude that `Op(G) = Op(H)`, but this is known
    for constants `c` only. The parameters of a `LAMBDA` are treated by
    `has_free_parameter`. *)
    match arg.core with
    | Ix n ->
        begin match (get_val_from_id cx n).core with
        | Fresh (_, Shape_op _, kind, _) -> kind <> Constant
        | _ -> not (Expr.SubstOp.is_leibniz cx arg)
        end
    | _ -> false


let is_rigid cx e =
    (* Whether `e` has the same value in all states. `e` has level
    information. *)
    (Expr.Levels.get_level e) = 0 && not (has_free_parameter cx e)


(* An operator (a `LAMBDA`) cannot be replaced by a symbol. *)
exception Cannot_coalesce of string


(* Coalescing of modal operators follows the paper. A main difference is that
we do not compute a set of bound rigid variables: the rigid variables of a
coalesced expression are its free constants, see "Names of coalesced
expressions" above.

The state of the visitor is the depth of nesting of sequents: 1 in the
sequent of the obligation, more in the sequents that occur in it.
*)
class coalesce_modal_visitor = object (self)
    inherit [int] Expr.Visit.map_visible_hyp as super

    val names: names = Hashtbl.create 17

    (* The declarations that are part of the identity of the symbols
    introduced so far, as positions counted from the front of the context.
    A symbol must not occur in the scope of a variable that is bound in the
    obligation and that is part of the identity of the symbol: the symbol
    does not depend on the bound variable, whereas the coalesced expression
    does. See the method `binder`. *)
    val mutable deps: int list = []

    method private symbol e key =
        deps <- List.rev_append key.deps deps;
        let op = Opaque (key_name key) @@ e in
        match List.rev key.args with
        | [] -> op
        | args -> Apply (op, args) @@ e

    method private coalesce cx e =
        let key = new_key ~closed:false in
        add_expr key cx 0 e;
        self#symbol e key

    method private coalesce_operator ((_, cx) as scx) e op args =
        (* Coalesce the application `e` of the non-Leibniz operator `op`.
        An argument that is constant, or at a position where `op` is
        Leibniz, remains an argument. The other arguments are part of the
        identity of the symbol. *)
        let key = new_key ~closed:false in
        let index = match e.core with
            | Apply (index, _) -> index
            | _ -> assert false in
        add key "(apply ";
        add_expr key cx 0 index;
        List.iter (fun (id, arg) ->
            add key " ";
            if (
                    (is_rigid cx arg)
                    || Expr.SubstOp.get_substitutive_arg op (id - 1)) then
                add_hole key (self#expr scx arg)
            else
                add_expr key cx 0 arg)
            (indexed_args args);
        add key ")";
        self#symbol e key

    method private binder ((_, cx) as scx) e =
        (* Map the expression `e`, which binds variables. Return `None` if
        a symbol introduced in `e` has a variable bound by `e` as part of
        its identity. *)
        let outer = deps in
        deps <- [];
        let e = super#expr scx e in
        let size = Deque.size cx in
        if List.exists (fun pos -> pos >= size) deps then begin
            deps <- outer;
            None
        end else begin
            deps <- List.rev_append deps outer;
            Some e
        end

    method private apply ((_, cx) as scx) e =
        match e.core with
        | Apply (_, args) when List.exists (is_non_leibniz_operator cx) args ->
            self#coalesce cx e
        (* modal expressions *)
        | Apply ({core=Internal (Builtin.Prime | Builtin.StrongPrime)},
                [{core=Ix n}]) when
                (let hyp = get_val_from_id cx n
                in match hyp.core with
                | Fresh _ -> true
                | Flex _ -> true
                | _ -> false)
                ->
            begin match (get_val_from_id cx n).core with
            | Flex _ ->
                (* the back-ends bind `x'` where they bind `x` *)
                ()
            | _ ->
                deps <- (Deque.size cx - n) :: deps
            end;
            Opaque (coalesce_primed_var cx n) @@ e
        | Apply ({core = Internal (
                Builtin.Prime | Builtin.StrongPrime
                | Builtin.Box _ | Builtin.Diamond
                | Builtin.Leadsto | Builtin.Actplus
                | Builtin.ENABLED | Builtin.Cdot
                | Builtin.UNCHANGED)}, _) ->
            self#coalesce cx e
        (* `ENABLED` or `\cdot` of an instantiated module (see
        `Expr.Action`) is a function of the values of the identifiers in it
        only if these are constants or variables. *)
        | Apply ({core = Opaque name}, _)
                when Expr.T.is_action_wrapper_name name
                    && has_free_parameter cx e ->
            self#coalesce cx e
        | Apply ({core = Ix n} as index, args) ->
            let hyp = get_val_from_id cx n in
            begin match hyp.core with
            (* user defined operators *)
            | Defn ({core = Operator _} as op, _, _, _) ->
                let not_to_coalesce =
                    let f (id, arg) =
                        let arg = Expr.Levels.compute_level cx arg in
                        if (
                                (is_rigid cx arg)
                                || Expr.SubstOp.get_substitutive_arg
                                        op (id - 1)) then
                            true
                        else false
                        in
                    List.for_all f (indexed_args args) in
                if not_to_coalesce then
                    super#expr scx e
                else
                    self#coalesce_operator scx e op args
            | Flex _ -> super#expr scx e
            | Fresh (op_name, _, kind, _) ->
                begin
                let coalesced_op = op_name in
                match kind with
                | Constant ->
                    (* let op = Opaque (coalesced_op.core) @@ index in *)
                    let op = index in
                    let args_ = List.map (self#expr scx) args in
                    Apply (op, args_) @@ e
                | _ ->
                    let expr = noprops (Internal TRUE) in
                    let op_ = (Operator (coalesced_op, expr)) @@ index in
                    self#coalesce_operator scx e op_ args
                end
            | FreshTuply _
            | Fact _ ->
                assert false  (* unexpected cases *)
            | Defn ({core=Recursive _}, _, _, _) ->
                (* not implemented case *)  assert false
            | Defn ({core=Instance _}, _, _, _) ->
                (* `INSTANCE` statements have been expanded *)  assert false
            | Defn ({core=Bpragma _}, _, _, _) ->
                (* unexpected back-end proof directive *)  assert false
            end
        | _ -> super#expr scx e

    method expr ((depth, cx) as scx) e =
        match e.core with
        | Apply _ ->
            let outer = deps in
            begin try self#apply scx e with Cannot_coalesce _ ->
                (* An argument is an operator in which a symbol depends
                on a parameter of the operator, as in `F(LAMBDA a : a')`.
                Coalesce the application. *)
                deps <- outer;
                self#coalesce cx e
            end
        (* A temporal quantifier is not a first-order quantifier:
        `\EE x : F` does not imply `\E x : F`. *)
        | Tquant _ ->
            self#coalesce cx e
        (* Fairness is a temporal formula: `x = y` does not imply
        `WF_x(A) <=> WF_y(A)`. The same holds for `[][A]_v` and `<><<A>>_v`;
        these and the actions `[A]_v` and `<<A>>_v` are normally expanded
        before coalescing (`Expr.Tla_norm.expand_action`). *)
        | Fair _ | Sub _ | Tsub _ ->
            self#coalesce cx e
        | Sequent sq when depth = 0 ->
            let (_, sq) = self#sequent (1, cx) sq in
            Sequent sq @@ e
        (* The first-order reading of a sequent that occurs in the
        obligation, as a quantified implication, is correct only if no
        coalesced expression in the sequent depends on what the sequent
        declares. For example `ASSUME NEW VARIABLE x, [](x = 1) PROVE x' = 1`
        is not `\A x, x' : h(x) => x' = 1`: the truth of `[](x = 1)` is not
        a function of the value of `x`. Otherwise, coalesce the sequent. *)
        | Sequent sq ->
            begin match self#binder (depth + 1, cx) e with
            | Some e -> e
            | None -> self#coalesce cx e
            end
        | Quant _ | Choose _ | SetSt _ | SetOf _ | Fcn _ | Let _ ->
            begin match self#binder scx e with
            | Some e -> e
            | None -> self#coalesce cx e
            end
        | Lambda _ ->
            begin match self#binder scx e with
            | Some e -> e
            | None ->
                raise (Cannot_coalesce
                    "a modal expression depends on a parameter of LAMBDA")
            end
        | _ -> super#expr scx e

    method hyp ((depth, cx) as scx) h =
        let h = unique_hyp_name names h in
        match h.core with
        | Fact (_, Visible, _) when depth = 1 ->
            (* omit a usable fact that cannot be coalesced *)
            let outer = deps in
            begin try super#hyp scx h with Cannot_coalesce msg ->
                deps <- outer;
                Errors.warn ~at:h "Assumption not used: %s." msg;
                let h = Fact (Internal Builtin.TRUE @@ h, Visible, Now) @@ h in
                (Expr.Visit.adj scx h, h)
            end
        | _ -> super#hyp scx h
end


let coalesce_modal cx e =
    let e = rename_with_loc cx e in
    let visitor = new coalesce_modal_visitor in
    try visitor#expr (0, cx) e with Cannot_coalesce msg ->
        Errors.warn ~at:e "Obligation not translated: %s." msg;
        Sequent {context=Deque.empty; active=Internal Builtin.FALSE @@ e} @@ e
