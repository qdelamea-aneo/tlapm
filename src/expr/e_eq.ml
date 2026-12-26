(* Equality of expressions up to the names of bound variables. See the
interface.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Property

open E_t

module M = Map.Make (String)


type identifiers = depth:int -> int -> int -> bool

type relation = {
  identifiers : identifiers;
  text : bool;  (* also compare what the names of subexpressions refer to *)
}

let rec for_all2 f xs ys = match xs, ys with
  | [], [] -> true
  | x :: xs, y :: ys -> f x y && for_all2 f xs ys
  | _ -> false

let option f x y = match x, y with
  | None, None -> true
  | Some x, Some y -> f x y
  | _ -> false

let is_label p = match p.core with
  | Nlabel _ | Xlabel _ -> true
  | Syntax -> false

let same_label p q = match p.core, q.core with
  | Nlabel (l, xs), Nlabel (m, ys) ->
      l = m && for_all2 (fun x y -> x.core = y.core) xs ys
  | Xlabel (l, xs), Xlabel (m, ys) ->
      l = m && for_all2 (fun (_, i) (_, j) -> i = j) xs ys
  | _ -> false

(* Lists of named components, in any order. *)
let named name f xs ys =
  let digest l =
    List.fold_right (fun (v, x) m -> M.add (name v) x m) l M.empty in
  List.length xs = List.length ys && M.equal f (digest xs) (digest ys)


let defn_name d = match d.core with
  | Operator (nm, _) | Bpragma (nm, _, _) | Instance (nm, _)
  | Recursive (nm, _) -> nm.core

(* `n` is the number of declarations around the two expressions, in the
expressions that are compared. *)
let rec expr_ (eq : relation) n e f =
  let expr = expr_ eq n in
  let under k = expr_ eq (n + k) in
  let exprs = for_all2 expr in
  match e.core, f.core with
  | Parens (e, p), Parens (f, q) when eq.text && is_label p && is_label q ->
      same_label p q && expr e f
  | Parens (e, p), _ when not (eq.text && is_label p) -> expr e f
  | _, Parens (f, q) when not (eq.text && is_label q) -> expr e f
  | Ix i, Ix j ->
      if i <= n || j <= n then i = j else eq.identifiers ~depth:n i j
  | Opaque p, Opaque q ->
      p = q
  | Internal b, Internal c ->
      b = c
  | Lambda (us, e), Lambda (vs, f) ->
      for_all2 (fun (_, s) (_, t) -> s = t) us vs
      && under (List.length us) e f
  | Apply (p, es), Apply (q, fs) ->
      expr p q && exprs es fs
  | Sequent s, Sequent t ->
      sequent_ eq n s t
  | Bang (e, ss), Bang (f, tt) ->
      expr e f && for_all2 (sel_ eq n) ss tt
  | With (e, _), With (f, _) ->
      expr e f
  | Let (ds, e), Let (es, f) ->
      defns_ eq n ds es && under (List.length ds) e f
  | If (e1, e2, e3), If (f1, f2, f3) ->
      expr e1 f1 && expr e2 f2 && expr e3 f3
  | List (q, es), List (r, fs) ->
      q = r && exprs es fs
  | Quant (q, bs, e), Quant (r, cs, f) ->
      q = r && bounds_ eq n bs cs && under (List.length bs) e f
  | Tquant (q, us, e), Tquant (r, vs, f) ->
      q = r && List.length us = List.length vs
      && under (List.length us) e f
  | Choose (_, dom, e), Choose (_, dom', f) ->
      option expr dom dom' && under 1 e f
  | SetSt (_, dom, e), SetSt (_, dom', f) ->
      expr dom dom' && under 1 e f
  | SetOf (e, bs), SetOf (f, cs)
  | Fcn (bs, e), Fcn (cs, f) ->
      bounds_ eq n bs cs && under (List.length bs) e f
  | SetEnum es, SetEnum fs
  | Tuple es, Tuple fs
  | Product es, Product fs ->
      exprs es fs
  | Arrow (a, b), Arrow (c, d) ->
      expr a c && expr b d
  | FcnApp (f, es), FcnApp (g, fs) ->
      exprs (f :: es) (g :: fs)
  | Rect fs, Rect gs
  | Record fs, Record gs ->
      (not eq.text || for_all2 (fun (l, _) (m, _) -> l = m) fs gs)
      && named Fun.id expr fs gs
  | Except (e, xs), Except (f, ys) ->
      let point p q = match p, q with
        | Except_dot x, Except_dot y -> x = y
        | Except_apply e, Except_apply f -> expr e f
        | _ -> false
      in
      expr e f
      && for_all2 (fun (p, e) (q, f) -> for_all2 point p q && expr e f) xs ys
  | Dot (e, x), Dot (f, y) ->
      expr e f && x = y
  | Sub (m, e, v), Sub (m', f, w)
  | Tsub (m, e, v), Tsub (m', f, w) ->
      m = m' && expr e f && expr v w
  | Fair (m, v, e), Fair (m', w, f) ->
      m = m' && expr v w && expr e f
  | Case (xs, e), Case (ys, f) ->
      for_all2 (fun (p, e) (q, f) -> expr p q && expr e f) xs ys
      && option expr e f
  | String x, String y -> x = y
  | Num (i, j), Num (k, l) ->
      i = k && j = l
  | At b, At c -> b = c
  | (Ix _ | Opaque _ | Internal _ | Lambda _ | Apply _ | Sequent _ | Bang _
    | With _ | Let _ | If _ | List _ | Quant _ | Tquant _ | Choose _ | SetSt _
    | SetOf _ | Fcn _ | SetEnum _ | Tuple _ | Product _ | Arrow _ | FcnApp _
    | Rect _ | Record _ | Except _ | Parens _ | Dot _ | Sub _ | Tsub _ | Fair _ | Case _
    | String _ | Num _ | At _
    (* not compared: these are removed by `Expr.Tuply_declarations` *)
    | QuantTuply _ | ChooseTuply _ | SetStTuply _ | SetOfTuply _
    | FcnTuply _), _ ->
      false

(* The domains are outside the scope of the bounds. *)
and bounds_ eq n bs cs =
  for_all2 (bound_ eq n) bs cs

and bound_ eq n (_, k, dom) (_, k', dom') =
  k = k' && match dom, dom' with
    | No_domain, No_domain
    | Ditto, Ditto -> true
    | Domain d, Domain e -> expr_ eq n d e
    | (No_domain | Ditto | Domain _), _ -> false

(* Each definition is in the scope of the previous ones. *)
and defns_ eq n ds es = match ds, es with
  | [], [] -> true
  | d :: ds, e :: es ->
      (not eq.text || defn_name d = defn_name e) &&
      defn_ eq n d e && defns_ eq (n + 1) ds es
  | _ -> false

and defn_ eq n d e = match d.core, e.core with
  | Operator (_, e), Operator (_, f)
  | Bpragma (_, e, _), Bpragma (_, f, _) ->
      expr_ eq n e f
  | Instance (_, i), Instance (_, j) ->
      instance_ eq n i j
  | (Operator _ | Bpragma _ | Instance _ | Recursive _), _ -> false

and sequent_ eq n s t =
  let rec hyps n hs gs = match Deque.front hs, Deque.front gs with
    | None, None -> expr_ eq n s.active t.active
    | Some (h, hs), Some (g, gs) -> hyp_ eq n h g && hyps (n + 1) hs gs
    | _ -> false
  in
  hyps n s.context t.context

and hyp_ eq n h g = match h.core, g.core with
  | Fresh (_, shp, k, dom), Fresh (_, shp', k', dom') ->
      k = k' && shp = shp' && begin match dom, dom' with
        | Unbounded, Unbounded -> true
        | Bounded (d, _), Bounded (e, _) -> expr_ eq n d e
        | (Unbounded | Bounded _), _ -> false
      end
  | Flex _, Flex _ -> true
  | Defn (d, _, _, ex), Defn (e, _, _, ex') ->
      defn_ eq n d e && ex = ex'
  | Fact (e, _, _), Fact (f, _, _) ->
      expr_ eq n e f
  | (Fresh _ | Flex _ | Defn _ | Fact _ | FreshTuply _), _ -> false

and instance_ eq n i j =
  let n = n + List.length i.inst_args in
  for_all2 (fun v w -> v.core = w.core) i.inst_args j.inst_args
  && i.inst_mod = j.inst_mod
  && named (fun v -> v.core) (expr_ eq n) i.inst_sub j.inst_sub

and sel_ eq n s t =
  let exprs = for_all2 (expr_ eq n) in
  match s, t with
  | Sel_down, Sel_down
  | Sel_left, Sel_left
  | Sel_right, Sel_right
  | Sel_at, Sel_at -> true
  | Sel_num i, Sel_num j -> i = j
  | Sel_inst es, Sel_inst fs -> exprs es fs
  | Sel_lab (l, es), Sel_lab (l', fs) -> l = l' && exprs es fs
  | (Sel_down | Sel_left | Sel_right | Sel_at | Sel_num _ | Sel_inst _
    | Sel_lab _), _ -> false


let expr_with identifiers e f = expr_ { identifiers ; text = false } 0 e f

let same = { identifiers = (fun ~depth:_ i j -> i = j) ; text = false }

let expr = expr_ same 0

let earlier_expr k =
  expr_with (fun ~depth i j -> if i > depth then i + k = j else i = j)
let exprs = for_all2 expr
let bounds = bounds_ same 0
let defn = defn_ same 0
let sequent = sequent_ same 0
let hyp = hyp_ same 0

let same_text = defn_ { same with text = true } 0
