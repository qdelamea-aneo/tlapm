(*
 * fingerprints.ml --- fingerprints management
 *
 * Author: Denis Cousineau <denis(at)cousineau.eu>
 *
 * Copyright (C) 2008-2010  INRIA and Microsoft Corporation
 *)

open Ext
open Proof.T


type ident =
  | No
  | Identvari of int
  | Identhypi of int
  | Identvar of string
  | Identhyp of string * string
  | IdentBPragma of string

(************************)
(***** Stack module ******)
(************************)

module Stack : sig
  type 'a t = private { mutable stack : 'a array; mutable length : int }
  val create : int -> 'a -> 'a t
  val get : 'a t -> int -> 'a
  val set : 'a t -> int -> 'a -> unit
  val push : 'a t -> 'a -> unit
  val pop : 'a t -> 'a
  val popn : 'a t -> int -> 'a list
end = struct

  type 'a t =  { mutable stack : 'a array ;
                 mutable length : int }


  let create n a = {stack = (Array.make n a); length = 0}

  let copy h = let cp = Array.copy h.stack in {stack=cp; length = h.length}

  let get h i = Array.get h.stack (h.length -i)

  let set h i v = Array.set h.stack (h.length -i) v

  let push h v =
    let l = Array.length h.stack in
      if h.length = l then
        begin let b = Array.make (2*l) (Array.get h.stack 0) in
          Array.blit h.stack 0 b 0 l;
          Array.set b l v;
          h.stack <- b;
          h.length <- h.length + 1
        end
      else begin
          assert (h.length < l);
          (Array.set h.stack h.length v);
          h.length <- h.length + 1
      end

  let rec pushn h v n =
    if n = 0 then () else push h v; pushn h v (n-1)

  let pushl h l =
    List.iter (push h) l

  let pop h = let res = get h 1 in h.length <- h.length -1; res

  let rec popn h m =
    let nl = (h.length-m) in
      if nl < 0 then failwith "Backend.Fingerprints.Stack.pop"
      else match m with
        | 0 -> []
        | n -> (pop h)::(popn h (n-1))

end


let print_stack h =
  let l = h.Stack.length in
  Printf.printf "\n (%d)" l;
  let to_st v n = begin match v with
    | Identvari i -> Printf.sprintf " @%d@ Identvari [%d]" (l-n) i
    | Identhypi i -> Printf.sprintf " @%d@ Identhypi [%d]" (l-n) i
    | Identhyp (kind, s) -> Printf.sprintf " @%d@ Identhyp [%s,%s]" (l-n) kind s
    | Identvar s -> Printf.sprintf " @%d@ Identvar [%s]" (l-n) s
    | IdentBPragma s -> Printf.sprintf "Identpragma [%s]" s
    | No -> Printf.sprintf " @%d@ [NO]" (l-n) end in
    Array.iteri (fun i (v,r) -> Printf.printf "%s (%s);" (to_st v i) (string_of_bool !r)) h.Stack.stack;
    Printf.printf "\n%!"


let pushlvars h l = (*assert false;*)
  List.iter (Stack.push h) (List.map (fun v -> (Identvar v, ref false)) l)

(************************)
(* Compute fingerprints *)
(************************)


open Ext
open Property
open Expr.T
open Expr.Subst

(* Warning: never change the numbers.  If you add a new built-in, add it
   at the end. Otherwise, the old fingerprints will become wrong. *)
let builtin_to_int bi =
  match bi with
  | Builtin.TRUE -> 0
  | Builtin.FALSE -> 1
  | Builtin.Implies -> 2
  | Builtin.Equiv -> 3
  | Builtin.Conj -> 4
  | Builtin.Disj -> 5
  | Builtin.Neg -> 6
  | Builtin.Eq -> 7
  | Builtin.Neq -> 8
  | Builtin.STRING -> 9
  | Builtin.BOOLEAN -> 10
  | Builtin.SUBSET -> 11
  | Builtin.UNION -> 12
  | Builtin.DOMAIN -> 13
  | Builtin.Subseteq -> 14
  | Builtin.Mem -> 15
  | Builtin.Notmem -> 16
  | Builtin.Setminus -> 17
  | Builtin.Cap -> 18
  | Builtin.Cup -> 19
  | Builtin.Prime -> 20
  | Builtin.StrongPrime -> 21
  | Builtin.Leadsto -> 22
  | Builtin.ENABLED -> 23
  | Builtin.UNCHANGED -> 24
  | Builtin.Cdot -> 25
  | Builtin.Actplus -> 26
  | Builtin.Box _ -> assert false
  | Builtin.Diamond -> 27
  | Builtin.Nat -> 28
  | Builtin.Int -> 29
  | Builtin.Real -> 30
  | Builtin.Plus -> 31
  | Builtin.Minus -> 32
  | Builtin.Uminus -> 33
  | Builtin.Times -> 34
  | Builtin.Ratio -> 35
  | Builtin.Quotient -> 36
  | Builtin.Remainder -> 37
  | Builtin.Exp -> 38
  | Builtin.Infinity -> 39
  | Builtin.Lteq -> 40
  | Builtin.Lt -> 41
  | Builtin.Gteq -> 42
  | Builtin.Gt -> 43
  | Builtin.Divides -> 44
  | Builtin.Range -> 45
  | Builtin.Seq -> 46
  | Builtin.Len -> 47
  | Builtin.BSeq -> 48
  | Builtin.Cat -> 49
  | Builtin.Append -> 50
  | Builtin.Head -> 51
  | Builtin.Tail -> 52
  | Builtin.SubSeq -> 53
  | Builtin.SelectSeq -> 54
  | Builtin.OneArg -> 55
  | Builtin.Extend -> 56
  | Builtin.Print -> 57
  | Builtin.PrintT -> 58
  | Builtin.Assert -> 59
  | Builtin.JavaTime -> 60
  | Builtin.TLCGet -> 61
  | Builtin.TLCSet -> 62
  | Builtin.Permutations -> 63
  | Builtin.SortSeq -> 64
  | Builtin.RandomElement -> 65
  | Builtin.Any -> 66
  | Builtin.ToString -> 67
  | Builtin.Unprimable -> 68
  | Builtin.Irregular -> 69


let bullet_to_int b =
  match b with
  | And -> 0
  | Or -> 1
  | Refs -> 2


let quantifier_to_int q =
  match q with
  | Forall -> 0
  | Exists -> 1


let modal_op_to_int m =
  match m with
  | Box -> 0
  | Dia -> 1


let fairness_op_to_int f =
  match f with
  | Weak -> 0
  | Strong -> 1


let time_to_string = function
  | Now -> "now"
  | Always -> "always"
  | NotSet -> "notset"


let to_string fp = Digest.to_hex (Digest.string (Buffer.contents fp))
(* FIXME: remove conversion to hex, watch out for FP files. *)

open Printf

let rec list ?(sep=fun buf -> bprintf buf ",") pr buf = function
  | [] -> ()
  | [x] -> pr buf x
  | x :: xs ->
      pr buf x ;
      sep buf ;
      list pr buf xs

let fp_bin buf = function
  | Builtin.Box false -> Buffer.add_string buf "$FakeBox"
  | Builtin.Box true  -> Buffer.add_string buf "$Box"
  | bin -> Printf.bprintf buf "$%d" (builtin_to_int bin)


(* The number of a bound identifier, 0 if it does not occur. *)
let bound_number = function
  | Identvari i, _ -> i
  | Identvar _, _ -> 0
  | _ -> assert false


let kind_to_string = function
  | Constant -> "CONSTANT"
  | State -> "STATE"
  | Action -> "ACTION"
  | Temporal -> "TEMPORAL"
  | Unknown -> "Unknown"


(* The kind of a declaration with a domain. *)
let bounded_kind_to_string = function
  | Constant -> "CON"
  | kind -> "CON" ^ kind_to_string kind


(* The number of arguments of an operator. *)
let shape_to_string = function
  | Shape_expr -> ""
  | Shape_op n -> "/" ^ string_of_int n


(* The pragmas of the module TLAPS are all defined as TRUE. *)
let is_pure_pragma e =
  match e.core with
  | Internal Builtin.TRUE
  | Lambda (_, {core = Internal Builtin.TRUE}) -> true
  | _ -> false


let rec fp_expr counthyp countvar stack buf e =
  let fps = fp_expr counthyp countvar stack in
  match e.core with
    | Ix n ->
       let c, r = Stack.get stack n in
       r := true;
       begin match c with
       | No -> bprintf buf "$V(%dSHOULD_NOT_APPEAR)" n
       | Identhyp (kind, s) ->
           Stack.set stack n (Identhypi (!counthyp),r);
           bprintf buf "$%s(%d)" kind !counthyp;
           incr counthyp
       | Identvar s ->
           Stack.set stack n (Identvari !countvar,r);
           bprintf buf "$PRM(%d)" !countvar;
           incr countvar
       | Identhypi i -> bprintf buf "$HYP(%d)" i
       | Identvari i -> bprintf buf "$PRM(%d)" i
       | IdentBPragma s -> bprintf buf "$BPragma(%s)" s
       end
    | Opaque s -> Buffer.add_string buf s
    | Internal bin -> fp_bin buf bin
    | Lambda (vs, e) ->
        let n = List.length vs in
        let l = List.map (fun (a,_) -> a.core) vs in
        let bu = Buffer.create 17 in
          pushlvars stack l;
          bprintf bu "%a" (fp_expr counthyp countvar stack) e;
          bprintf buf "$Lam(";
          let vars = List.rev (Stack.popn stack n) in
            List.iter2
              (fun v (_, shp) ->
                bprintf buf "%d%s." (bound_number v) (shape_to_string shp))
              vars vs;
            bprintf buf "%s)" (Buffer.contents bu);
    | Sequent sq ->
        fp_sequent ~nested:true counthyp countvar stack buf sq
    | Apply (o, es) ->
        begin
          match o.core with
            | Ix n ->
                begin
                  match Stack.get stack n with
                    | IdentBPragma s, _ -> bprintf buf "$BPragma(%s)" s
                    | _ -> bprintf buf "$OpApp(%a;%a)" fps o (list fps) es
                end
            |  _ ->  bprintf buf "$OpApp(%a;%a)" fps o (list fps) es
        end
    | With (e, _) ->
        fp_expr counthyp countvar stack buf e
    | If (e, f, g) ->
        bprintf buf "$If(%a,%a,%a)" fps e fps f fps g
    | List (q, es) ->
        bprintf buf "$List(%d;%a)" (bullet_to_int q) (list fps) es
    | Let (ds, e) ->
        fp_let counthyp countvar stack buf ds e
    | Quant (q, bs, e) ->
        let n = List.length bs in
        let l = strings_of_bounds bs in
        (*let bounds = (fp_bounds count stack) bs in*)
         let bu = Buffer.create 17 in
           pushlvars stack l;
           bprintf bu "%a" (fp_expr counthyp countvar stack) e;
           bprintf buf "$Quant(%d;" (quantifier_to_int q);
          let vars = List.rev (Stack.popn stack n) in
            bprintf buf "%s.%s)" (fp_bounds counthyp countvar stack vars bs) (Buffer.contents bu);
    | Tquant (q, vs, e) ->
        let n = List.length vs in
        let l = List.map (fun (a) -> a.core) vs in
          let bu = Buffer.create 17 in
           pushlvars stack l;
           bprintf bu "%a" (fp_expr counthyp countvar stack) e;
           bprintf buf "$Tquant(%d" (quantifier_to_int q);
           let vars = List.rev (Stack.popn stack n) in
            List.iter
              (fun v -> bprintf buf "%d." (match v with Identvari i,_ -> i
              | Identvar _,_ -> 0
              | _ -> assert false))
              vars;
            bprintf buf "%s)" (Buffer.contents bu);
    | Choose (hint, None, e) ->
        let bu = Buffer.create 17 in
        Stack.push stack (Identvar hint.core,ref false);
          bprintf bu "%a" (fp_expr counthyp countvar stack) e;
          let v = Stack.pop stack in
        bprintf buf "$Ch(%d:%s)" (match v with Identvari i,_ -> i
              | Identvar _,_ -> 0
              | _ -> assert false) (Buffer.contents bu)
    | Choose (hint, Some d, e) ->
        let bu = Buffer.create 17 in
          Stack.push stack (Identvar hint.core, ref false);
          bprintf bu "%a" (fp_expr counthyp countvar stack) e;
           let v = Stack.pop stack in
         bprintf buf "$Bch(%d:%a;%s)"
           (match v with Identvari i,_ -> i
              | Identvar _,_ -> 0
              | _ -> assert false)
           (fp_expr counthyp countvar stack) d
           (Buffer.contents bu)
    | SetSt (hint, d, e) ->
        let bu = Buffer.create 17 in
          Stack.push stack (Identvar hint.core, ref false);
          bprintf bu "%a" (fp_expr counthyp countvar stack) e;
           let v = Stack.pop stack in
         bprintf buf "$SSt(%d:%a;%s)"
           (match v with Identvari i,_ -> i
              | Identvar _,_ -> 0
              | _ -> assert false)
           (fp_expr counthyp countvar stack) d
           (Buffer.contents bu)
    | SetOf (e, bs) ->
        let n = List.length bs in
        let l = strings_of_bounds bs in
        (*let vars = String.concat "." l in*)
         let bu = Buffer.create 17 in
           pushlvars stack l;
           bprintf bu "%a" (fp_expr counthyp countvar stack) e;
           bprintf buf "$Sof(";
          let vars = List.rev (Stack.popn stack n) in
            bprintf buf "%s.%s)" (fp_bounds counthyp countvar stack vars bs) (Buffer.contents bu);
    | SetEnum es ->
        bprintf buf "$Set(%a)" (list fps) es
    | Tuple es ->
        bprintf buf "$Tup(%a)" (list fps) es
    | Product es ->
        bprintf buf "$Prod(%a)" (list fps) es
    | Fcn (bs, e) ->
        let n = List.length bs in
        let l = strings_of_bounds bs in
         let bu = Buffer.create 17 in
           pushlvars stack l;
           bprintf bu "%a" (fp_expr counthyp countvar stack) e;
           bprintf buf "$Fcn(";
          let vars = List.rev (Stack.popn stack n) in
            bprintf buf "%s.%s)" (fp_bounds counthyp countvar stack vars bs) (Buffer.contents bu);
    | FcnApp (f, es) ->
        bprintf buf "$FcnApp(%a;%a)"
          fps f (list fps) es
    | Arrow (e, f) ->
        bprintf buf "$Arrow(%a,%a)"
          fps e fps f
    | Rect fs ->
        bprintf buf "$Rect(%a)" (list (fp_field counthyp countvar stack)) fs
    | Record fs ->
        bprintf buf "$Record(%a)" (list (fp_field counthyp countvar stack)) fs
    | Except (e, xs) ->
        bprintf buf "$Except(%a,%a)"
          fps e (list (fp_exspec counthyp countvar stack)) xs
    | Dot (e, f) ->
        bprintf buf "$Dot(%a,%s)" fps e f
    | Sub (m, e, f) ->
        bprintf buf "$Sub(%d,%a,%a)" (modal_op_to_int m) fps e fps f
    | Tsub (m, e, f) ->
        bprintf buf "$Tsub(%d,%a,%a)" (modal_op_to_int m) fps e fps f
    | Fair (m, e, f) ->
        bprintf buf "$Fair(%d,%a,%a)" (fairness_op_to_int m) fps e fps f
    | Case (arms, Some oth) ->
        bprintf buf "$Case(%a,%a)"
          (list (fp_arm counthyp countvar stack)) arms fps oth
    | Case (arms, None) ->
        bprintf buf "$Case(%a,)"
          (list (fp_arm counthyp countvar stack)) arms
    | String s ->
        bprintf buf "%S" s
    | Num (m, n) ->
        bprintf buf "$Num(%s,%s)" m n
    | At except ->
        Buffer.add_string buf (if except then "$At" else "$AtStep")
    | Parens (e, _) ->
        fp_expr counthyp countvar stack buf e
    | Bang _ ->
        Errors.bug ~at:e "Expr.Fingerprint: Bang"
    | QuantTuply _
    | ChooseTuply _
    | SetStTuply _
    | SetOfTuply _
    | FcnTuply _ -> assert false


(* What the fingerprint tells about an obligation is the obligation itself, up
   to the names of variables, of bound identifiers and of definitions: every
   declaration and definition that it uses, directly or not, is written. So
   two obligations with the same fingerprint are both valid, or none is,
   whatever tlapm and the back-ends read of the obligation.

   This includes the bodies of the hidden definitions. The back-ends do not
   see them, but the obligation that they receive depends on them: on their
   levels, on the parameters in which they are Leibniz, on the declarations to
   which they can refer.

   There are two exceptions. The declarations and definitions that are not
   used are not written, except for the domains: they do not change the
   meaning. The assumptions that are hidden in the context of the obligation
   (not in a `nested` sequent) are not written: the obligation says more
   without them, and they are removed before the front-ends (see
   `Prep.without_hidden_assumptions`). *)
and fp_sequent ~nested counthyp countvar stack buf sq =
  (* The counters are those of the enclosing sequent, if any: with counters of
     its own, a nested sequent would give to the identifiers that it uses first
     the numbers of other identifiers of the enclosing sequent. *)
  let rec spin stack cx = match Deque.front cx with
    | None ->
        bprintf buf "$Goal(%a)" (fp_expr counthyp countvar stack) sq.active
    | Some (h, cx) ->
         match h.core with
          | Fresh (hint, shp, kind, Unbounded) ->
              let kind = kind_to_string kind in
              Stack.push stack (Identhyp (kind, hint.core), ref false);
              spin stack cx;
              fp_decl buf (kind ^ hint.core ^ shape_to_string shp)
                (Stack.pop stack)
          | Fresh (hint, shp, kind, Bounded (e, vis)) ->
              let kind = bounded_kind_to_string kind in
              Stack.push stack (Identhyp (kind, hint.core), ref false);
              spin stack cx;
              let v = Stack.pop stack in
              fp_decl buf (kind ^ shape_to_string shp) v;
              (* the assumption "x \in S" matters even if x is not used *)
              if vis = Visible || nested then
                bprintf buf "$%s(%s;%a)"
                  (match vis with Visible -> "Dom" | Hidden -> "HiddenDom")
                  (match v with
                    | Identhypi i, _ -> string_of_int i
                    | _ -> "_")
                  (fp_expr counthyp countvar stack) e
          | Defn ({core = Recursive (hint, shp)}, _, _, _) ->
              Stack.push stack (Identhyp ("REC", hint.core), ref false);
              spin stack cx;
              fp_decl buf ("REC" ^ shape_to_string shp) (Stack.pop stack)
          | Flex hint ->
              Stack.push stack (Identhyp ("VAR", hint.core), ref false);
              spin stack cx;
              (* Where a variable is declared matters: an operator that
              is declared or defined after it may depend on it, one
              that is declared or defined before it does not (see
              `Coalesce.may_refer_to`). *)
              fp_decl buf "VAR" (Stack.pop stack)
          | Defn ({core = Bpragma (nm, e, _)} as op, wd, _, ex)
            when not (is_pure_pragma e) ->
             (* It is also an operator that formulas can use. It is expanded
                also if it is hidden (see `Prep.expand_defs`). *)
             bprintf buf "$BPragma(%s)" nm.core;
             let h = Defn (Operator (nm, e) @@ op, wd, Visible, ex) @@ h in
             spin stack (Deque.cons h cx)
          | Defn ({core = Bpragma (nm, _, _)}, _, _, _) ->
             Stack.push stack (IdentBPragma nm.core, ref false);
             spin stack cx;
             ignore (Stack.pop stack)
          | Defn ({core = Operator (hint, e)}, _, vis, _) ->
             Stack.push stack (Identhyp ("HYP", hint.core), ref false);
             spin stack cx;
             (* The definitions before this one that its body uses are used,
                too: they are still on the stack. *)
             begin match Stack.pop stack with
             | Identhypi i, _ ->
                 bprintf buf "$%s(%d;%a)"
                   (match vis with Visible -> "Def" | Hidden -> "HiddenDef") i
                   (fp_expr counthyp countvar stack) e
             | _ -> ()
             end
          | Defn ({core = Instance _}, _, _, _) -> assert false
          | Fact (e, vis, tm) ->
             Stack.push stack (Identhyp ("FACT", ""), ref false);
             spin stack cx;
             fp_decl buf "FACT" (Stack.pop stack);
             if vis = Visible || nested then
               bprintf buf "$%s(%a,%s)"
                 (match vis with Visible -> "Fact" | Hidden -> "HiddenFact")
                 (fp_expr counthyp countvar stack) e
                 (time_to_string tm)
          | FreshTuply _ ->
             assert false  (* unexpected case *)
  in
  spin stack sq.context

(* The declaration of a used identifier, with its number. The number tells
   which identifiers belong to a nested sequent, and which to the context. *)
and fp_decl buf kind (v, used) =
  if !used then
    bprintf buf "$Decl(%s,%d)" kind
      (match v with Identhypi i -> i | _ -> assert false)

and fp_let counthyp countvar stack buf ds e =
  let rec spin stack = function
    | [] -> fp_expr counthyp countvar stack buf e
    | d :: ds -> begin match d.core with
        | Operator (hint, e)
        | Bpragma (hint, e, _) ->
            fp_expr counthyp countvar stack buf e ;
            Buffer.add_char buf '.' ;
            Stack.push stack (Identvar hint.core, ref false);
            spin stack ds;
            (* the number tells which definition the body refers to *)
            bprintf buf ";%d" (bound_number (Stack.pop stack))
        | Instance _ ->
            Errors.bug ~at:d "Backend.Fingerprints.fp_let: INSTANCE 3"
        | _ ->
            Errors.bug ~at:d "Backend.Fingerprints.fp_let: other"
      end
  in
  bprintf buf "$Let(";
  spin stack ds;
  bprintf buf ")"

(* Every bound identifier gets its number, also those without a domain:
   otherwise \A u : \E v : u = 0 and \A u : \E v : v = 0 have the same
   fingerprint. *)
and fp_bounds counthyp countvar stack vars = function
  | [] -> ""
  | (_, kind, bd) :: bs ->
      let i = string_of_int (bound_number (List.hd vars))
        ^ (if kind = Constant then "" else "/" ^ kind_to_string kind) in
      let res = begin match bd with
        | Domain d ->
             Printf.sprintf "%s:%s," i
               (let b = Buffer.create 17 in fp_expr counthyp countvar stack b d; Buffer.contents b)
        | Ditto -> Printf.sprintf "%s:," i
        | No_domain -> Printf.sprintf "%s," i
      end in
      res^(fp_bounds counthyp countvar stack (List.tl vars) bs)

and fp_field counthyp countvar stack buf (fld, e) =
  bprintf buf "(%s,%a)" fld (fp_expr counthyp countvar stack) e

and fp_exspec counthyp countvar stack buf (trail, e) =
  bprintf buf "(%a=%a)"
    (list ~sep:(fun _ -> ()) (fp_expoint counthyp countvar stack)) trail
    (fp_expr counthyp countvar stack) e

and fp_expoint counthyp countvar stack buf = function
  | Except_dot s ->
      bprintf buf ".%s" s
  | Except_apply e ->
      bprintf buf "[%a]" (fp_expr counthyp countvar stack) e

and fp_arm counthyp countvar stack buf (p, e) =
  bprintf buf "(%a,%a)" (fp_expr counthyp countvar stack) p (fp_expr counthyp countvar stack) e

let print_fp sq buf =
    (* Print the buffer contents, which are the string from which the
    fingerprint is computed.
    *)
    print_string "\nExpression:\n";
    let cx = Deque.empty in
    print_string (Expr.Fmt.string_of_expr cx (noprops (Sequent sq)) );
    print_string "\nString used to create fingerprint:\n";
    Buffer.output_buffer stdout buf;
    print_string "\nEnd of string used to create fingerprint\n\n"


let verdicts ob =
    let enabledrules =
        match Property.query ob.Proof.T.obl Expr.Enabled_rules.allowed with
        | Some true -> ";ENABLEDrules allowed"
        | Some false -> ";ENABLEDrules refused"
        | None -> "" in
    let tquant =
        match Property.query ob.Proof.T.obl Expr.Tquant.fingerprint with
        | Some verdict -> ";" ^ verdict
        | None -> "" in
    enabledrules ^ tquant


let fingerprint ob =
    let sq = ob.obl.core in
    let buf = Buffer.create 1024 in
    fp_sequent ~nested:false
        (ref 1) (ref 1) (Stack.create 5 (No, ref false)) buf sq;
    Buffer.add_string buf (verdicts ob);
    (* print_fp sq buf; *)
    to_string buf


(* adds its fingerprint to an obligation *)
let write_fingerprint ob =
    {ob with fingerprint = Some (fingerprint ob)}


let%test_module "fingerprints" = (module struct
  let ix n = noprops (Ix n)
  let zero = noprops (Num ("0", ""))
  let apply op es = noprops (Apply (op, es))
  let hint = noprops "x"
  let fact ?(vis = Visible) ?(tm = Now) e = noprops (Fact (e, vis, tm))
  let fresh ?(shp = Shape_expr) dom = noprops (Fresh (hint, shp, Constant, dom))
  let variable = noprops (Flex hint)
  let define ?(vis = Visible) e =
    noprops (Defn (noprops (Operator (hint, e)), User, vis, Local))
  let sequent context active = { context = Deque.of_list context ; active }
  let same (hs1, e1) (hs2, e2) =
    let fingerprint (hs, e) = fingerprint {
        id = None ; obl = noprops (sequent hs e) ; fingerprint = None ;
        kind = Ob_main } in
    fingerprint (hs1, e1) = fingerprint (hs2, e2)

  let%test "what is not used does not matter" =
    same ([define zero ; fresh Unbounded ; variable], ix 1)
      ([variable], ix 1)

  let%test "bodies of definitions, usable or hidden, used directly or not" =
    List.for_all (fun vis ->
      let obligation e =
        ([variable ; variable ; define ~vis e ; define ~vis (ix 1)],
         apply (ix 4) [ix 1]) in
      same (obligation (ix 1)) (obligation (ix 1))
      && not (same (obligation (ix 1)) (obligation (ix 2)))
      && not (same (obligation (ix 1)) (obligation zero)))
      [Visible ; Hidden]

  let%test "usable or hidden" =
    not (same ([define zero], ix 1) ([define ~vis:Hidden zero], ix 1))

  let%test "the order of a definition and a variable" =
    not (same
      ([variable ; define ~vis:Hidden (ix 1) ; variable],
       apply (ix 2) [ix 1])
      ([variable ; define ~vis:Hidden (ix 1)],
       apply (ix 1) [ix 2]))

  let%test "hidden assumptions of the context" =
    same ([fact ~vis:Hidden zero ; fresh (Bounded (zero, Hidden))], ix 1)
      ([fact ~vis:Hidden (ix 1) ; fresh (Bounded (ix 1, Hidden))], ix 1)

  (* they make a fact weaker *)
  let%test "hidden assumptions of nested sequents" =
    let differ h1 h2 =
      let obligation h = ([fact (noprops (Sequent (sequent [h] zero)))], zero) in
      not (same (obligation h1) (obligation h2)) in
    let one = noprops (Num ("1", "")) in
    let hidden e = fact ~vis:Hidden e in
    let domain e = fresh (Bounded (e, Hidden)) in
    differ (hidden zero) (hidden one)
    && differ (hidden zero) (fact zero)
    && differ (domain zero) (domain one)
    && differ (domain zero) (fresh (Bounded (zero, Visible)))

  let%test "times of facts" =
    let obligation tm = ([fact ~tm zero], zero) in
    not (same (obligation Now) (obligation Always))
    && not (same (obligation Now) (obligation NotSet))

  let%test "numbers of arguments" =
    let parameter shp = ([], noprops (Lambda ([(hint, shp)], zero))) in
    not (same (parameter Shape_expr) (parameter (Shape_op 1)))
    && not (same ([fresh Unbounded], ix 1)
      ([fresh ~shp:(Shape_op 1) Unbounded], ix 1))
end)
