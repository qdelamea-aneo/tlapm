(* Checked proof rules for the temporal quantifiers `\EE` and `\AA`.

A rule is requested with a pragma of the module `TLAPS` (`EEIntro`,
`EEElim`, `AAIntro`, `AAElim`, `EEHistory`, `EEClock`, `EEPace`,
`EEProphecy`).
The function `check` below inspects ONE proof obligation (its whole
context, including hidden hypotheses and definitions, and its goal) and
either accepts it or refuses it with an explanation.  No backend prover is
involved, and nothing here modifies the obligation.

Everything is decided on FULLY UNFOLDED formulas: all definitions that a
formula can reach (whatever their visibility: user definitions, `LET`,
names of steps and theorems, operators of instantiated modules) are
replaced by their bodies and beta-redexes are reduced (`unfold`).  The
levels used below are computed by the strict function `slevel` of this
module, never by `E_levels` (which accepts `[][A]_v` for any `A`, gives an
unknown identifier the level 0, etc.).

Semantics.  `sigma |= \EE x : F` iff there are `rho` equal to `sigma` up to
stuttering and `tau` equal to `rho` except for the values of `x` such that
`tau |= F`.  `\AA x : F` is `~ \EE x : ~F`.  This is a semantics only for
formulas all of whose temporal quantifiers have a body that is invariant
under stuttering; `wf` checks this.  A sequent is read at one behavior.

Whenever a condition cannot be decided, the obligation is refused.
*)
open Ext
open Property
open E_t

module B = Builtin
module Dq = Deque
module Subst = E_subst
module Fmt = E_fmt

module IntSet = Set.Make (struct
  type t = int
  let compare (a : int) (b : int) = Stdlib.compare a b
end)


(****************************************************************************)
(* Provenance of facts                                                      *)
(****************************************************************************)

(* A `Fact` hypothesis carries this property when it stands for something
   that has been PROVED from the hypotheses that precede it (a theorem, a
   proved step, a fact cited in `BY` / `USE` for which a proof obligation
   exists), as opposed to an ASSUMPTION (hypothesis of a theorem or of a
   step, `HAVE`, `CASE`, `PICK`, ...).

   Invariant: if a behavior satisfies all the facts WITHOUT this property
   that precede a fact with the property, then it satisfies that fact too
   (provided the other obligations of the proof are valid).

   The property is assigned in `Module.T.hyps_of_modunit`,
   `Module.Gen.generate` and `Proof.Gen`, and nowhere else.  Losing it is
   harmless (the fact is then treated as an assumption). *)
let derived : unit pfuncs = Property.make "Expr.Tquant.derived"

let mark_derived (h : hyp) : hyp =
  match h.core with
  | Fact _ -> assign h derived ()
  | _ -> h

let is_derived (h : hyp) : bool =
  match h.core with
  | Fact _ -> has h derived
  | _ -> false


(****************************************************************************)
(* Refusals                                                                 *)
(****************************************************************************)

exception Refuse of string

let refuse fmt = Format.kasprintf (fun s -> raise (Refuse s)) fmt


(****************************************************************************)
(* Unfolding                                                                *)
(****************************************************************************)

(* The context of the obligation, with the unfolded bodies of its
   definitions.  `bodies.(p)` is the body of the definition at position `p`
   (counted from 0 at the front of the context), unfolded, in the context
   made of the `p` hypotheses that precede it. *)
type top = {
  hyps : hyp array ;
  bodies : (expr * int) option Lazy.t array ;  (* with the cost, see [spend] *)
  mutable fuel : int ;
}

(* Unfolding can produce a formula whose size is exponential in the size
   of the module (D1 == <<D0, D0>>, D2 == <<D1, D1>>, ...).  The number of
   nodes that [unfold] may visit or copy for one obligation is bounded, so
   that such an obligation is refused quickly, for a stated reason, and
   with the same verdict on every run (and not when tlapm's wall-clock
   watchdog happens to fire).  The exception is not [Refuse]: no handler
   below may take it for the failure of one alternative and go on. *)
exception Too_large

let max_unfold_nodes = 3_000_000

let spend (top : top) (k : int) : unit =
  top.fuel <- top.fuel - k;
  if top.fuel < 0 then raise Too_large

(* The operator that represents ENABLED of an instantiated module; it is
   never the name of a definition (see `E_t.enabled_wrapper_name`). *)
let enabled_wrapper = E_t.enabled_wrapper_name

let unditto (bs : bounds) : bounds =
  let rec spin prev = function
    | [] -> []
    | (v, k, Ditto) :: bs ->
        begin match prev with
          | Some d -> (v, k, Domain d) :: spin prev bs
          | None -> refuse "malformed list of bounds"
        end
    | ((_, _, Domain d) as b) :: bs -> b :: spin (Some d) bs
    | ((_, _, No_domain) as b) :: bs -> b :: spin None bs
  in
  spin None bs

let is_true e = match e.core with
  | Internal B.TRUE -> true
  | _ -> false

(* The number of arguments of a builtin operator, 0 for a builtin constant
   (`TRUE`, `Nat`, ...); [None] for the operators of the module TLC, which
   are not supported.  An application of a builtin to another number of
   arguments is not a TLA+ expression (tlapm's own parser lets some of
   them through: it does not check the arity of operator arguments). *)
let builtin_arity (b : B.builtin) : int option =
  match b with
  | B.TRUE | B.FALSE | B.STRING | B.BOOLEAN
  | B.Nat | B.Int | B.Real | B.Infinity -> Some 0
  | B.Neg | B.SUBSET | B.UNION | B.DOMAIN | B.Uminus
  | B.Seq | B.Len | B.Head | B.Tail
  | B.Prime | B.StrongPrime | B.ENABLED | B.UNCHANGED
  | B.Box _ | B.Diamond | B.Unprimable | B.Irregular -> Some 1
  | B.Implies | B.Equiv | B.Conj | B.Disj | B.Eq | B.Neq
  | B.Subseteq | B.Mem | B.Notmem | B.Setminus | B.Cap | B.Cup
  | B.Plus | B.Minus | B.Times | B.Ratio | B.Quotient | B.Remainder
  | B.Exp | B.Lteq | B.Lt | B.Gteq | B.Gt | B.Divides | B.Range
  | B.BSeq | B.Cat | B.Append | B.SelectSeq
  | B.Leadsto | B.Cdot | B.Actplus -> Some 2
  | B.SubSeq -> Some 3
  | B.OneArg | B.Extend | B.Print | B.PrintT | B.Assert
  | B.JavaTime | B.TLCGet | B.TLCSet | B.Permutations
  | B.SortSeq | B.RandomElement | B.Any | B.ToString -> None

(* [check_builtin_arity b n]: the builtin [b] may be applied to [n] > 0
   arguments *)
let check_builtin_arity (b : B.builtin) (n : int) : unit =
  match builtin_arity b with
  | Some k when k = n -> ()
  | Some 0 ->
      refuse "the constant %s is applied to %d argument(s): this is not a \
              TLA+ expression (an operator argument has the wrong arity)"
        (B.builtin_to_string b) n
  | Some k ->
      refuse "the builtin operator %s is applied to %d argument(s) instead \
              of %d: this is not a TLA+ expression (an operator argument \
              has the wrong arity)" (B.builtin_to_string b) n k
  | None -> ()  (* not supported: [slevel] refuses it *)

(* Conjunctions and disjunctions are put in one canonical form: a flat
   `List (And, _)` (resp. `List (Or, _)`) with at least two elements.
   This identifies bulleted lists, infix operators and their nestings. *)
let mk_junction (b : bullet) (es : expr list) (at : expr) : expr =
  let rec flat acc = function
    | [] -> List.rev acc
    | e :: es ->
        begin match e.core with
          | List (c, fs) when c = b -> flat (List.rev_append fs acc) es
          | _ -> flat (e :: acc) es
        end
  in
  match flat [] es with
  | [e] -> e
  | es -> List (b, es) @@ at

(* [unfold top n d e]: the expression [e], which lives in the context made
   of the first [n] hypotheses of [top] followed by [d] local binders, with
   every reference to a definition replaced by its body.  The result lives
   in the same context.  It contains no reference to a `Defn`, no `Let`,
   no `Parens`, no beta-redex. *)
let rec unfold (top : top) (n : int) (d : int) (e : expr) : expr =
  let self = unfold top n in
  spend top 1;
  match e.core with
  | Ix m ->
      if m <= d then e
      else begin
        let p = n - (m - d) in
        if p < 0 || p >= n then refuse "internal error: dangling index";
        match top.hyps.(p).core with
        | Fresh _ | Flex _ -> e
        | Defn ({core = Operator (nm, _) | Bpragma (nm, _, _)}, _, _, _)
              when E_t.is_reserved_wrapper_name nm.core ->
            (* Defence in depth.  `EnabledWrapper` and `CdotWrapper` were
               the names of the intermediate form of ENABLED and \cdot of
               an instantiated module, and the module TLAPS defined them
               as FALSE.  That form is no longer bound to any definition
               (`E_t.enabled_wrapper_name`), but a definition with such a
               name, under any INSTANCE prefix (`R!EnabledWrapper`,
               `R!I!CdotWrapper`), is never unfolded here: should the
               wrapper ever be resolved to a definition again, its body
               would not be the meaning of the operator. *)
            refuse "the definition of %s cannot be unfolded: this name is \
                    reserved for tlapm's internal form of ENABLED and of \
                    the composition of actions" nm.core
        | Defn ({core = Operator _ | Bpragma _}, _, _, _) ->
            begin match Lazy.force top.bodies.(p) with
              | Some (b, cost) ->
                  (* the body is copied: [cost] is at least its size *)
                  spend top cost;
                  Subst.app_expr (Subst.shift m) b
              | None -> refuse "internal error: definition without a body"
            end
        | Defn ({core = Recursive (nm, _)}, _, _, _) ->
            refuse "the recursive operator %s cannot be unfolded" nm.core
        | Defn ({core = Instance (nm, _)}, _, _, _) ->
            refuse "the instance %s cannot be unfolded" nm.core
        | Fact _ ->
            refuse "internal error: reference to a fact"
        | FreshTuply _ ->
            refuse "tuple declarations are not supported"
      end
  | Internal _ | Opaque _ | String _ | Num _ -> e
  | Parens (e, _) -> self d e
  | With (e, _) -> self d e
  | Apply (op, args) ->
      let op = self d op in
      let args = List.map (self d) args in
      let nargs = List.length args in
      (* The head of an application must be an operator with [nargs]
         parameters: a LAMBDA (a definition, after unfolding), a builtin
         operator, a declared operator.  Anything else is not a TLA+
         expression and is refused. *)
      begin match op.core with
        | _ when nargs = 0 ->
            begin match op.core with
              | Lambda _ -> refuse "an operator is applied to no arguments"
              | _ -> op
            end
        | Lambda (vs, _) ->
            if List.length vs <> nargs then
              refuse "an operator is applied to the wrong number of arguments";
            (* [Subst.normalize] reduces the beta-redex.  The result is
               unfolded again: the substitution of the arguments can make
               new conjunctions inside conjunctions, `[]` applied to
               `[A]_v`, and applications of the arguments that were
               passed for operator parameters; the second pass puts the
               former in canonical form and checks the latter.  (The
               result contains no definition and no redex, so that this
               pass only rebuilds it.) *)
            let r =
              try Subst.normalize op args @@ e
              with Failure msg -> refuse "cannot reduce an application (%s)" msg
            in
            self d r
        | Internal b ->
            check_builtin_arity b nargs;
            begin match b, args with
              | B.Conj, _ -> mk_junction And args e
              | B.Disj, _ -> mk_junction Or args e
              (* `[][A]_v` is `[]` applied to `[A]_v`, and likewise for
                 `<><<A>>_v`: the two parsers represent it differently
                 (`Tsub` or an application); one form is used here. *)
              | B.Box true, [{core = Sub (Box, a, v)}] -> Tsub (Box, a, v) @@ e
              | B.Diamond, [{core = Sub (Dia, a, v)}] -> Tsub (Dia, a, v) @@ e
              | _ -> Apply (op, args) @@ e
            end
        | Opaque _ ->
            (* [slevel] knows the only form with a meaning, the
               intermediate form of ENABLED *)
            Apply (op, args) @@ e
        | Ix m when m <= d ->
            (* a parameter of an enclosing LAMBDA (inside the body of a
               definition, before it is applied), or a bound identifier:
               [slevel] refuses the latter *)
            Apply (op, args) @@ e
        | Ix m ->
            let p = n - (m - d) in
            if p < 0 || p >= n then refuse "internal error: dangling index";
            begin match top.hyps.(p).core with
              | Fresh (_, Shape_op k, _, _) when k = nargs ->
                  Apply (op, args) @@ e
              | Fresh (nm, Shape_op k, _, _) ->
                  refuse "the operator %s, declared with %d parameter(s), is \
                          applied to %d argument(s)" nm.core k nargs
              | _ ->
                  refuse "%s is not an operator, but it is applied to %d \
                          argument(s): this is not a TLA+ expression (an \
                          operator argument has the wrong arity)"
                    (hyp_name top.hyps.(p)) nargs
            end
        | _ ->
            refuse "an expression that is not an operator is applied to %d \
                    argument(s): this is not a TLA+ expression (an operator \
                    argument has the wrong arity)" nargs
      end
  | Let ([], b) -> self d b
  | Let (df :: dfs, b) ->
      begin match df.core with
        | Operator (_, body)
        | Bpragma (_, body, _) ->
            let body = self d body in
            let rest = Let (dfs, b) @@ e in
            self d (Subst.app_expr (Subst.scons body (Subst.shift 0)) rest)
        | Recursive (nm, _) ->
            refuse "the recursive operator %s (LET) cannot be unfolded" nm.core
        | Instance (nm, _) ->
            refuse "the instance %s (LET) cannot be unfolded" nm.core
      end
  | Lambda (vs, b) ->
      Lambda (vs, self (d + List.length vs) b) @@ e
  | If (a, b, c) ->
      If (self d a, self d b, self d c) @@ e
  | List ((And | Refs), es) ->
      begin match es with
        | [] -> Internal B.TRUE @@ e
        | _ -> mk_junction And (List.map (self d) es) e
      end
  | List (Or, es) ->
      begin match es with
        | [] -> refuse "empty disjunction"
        | _ -> mk_junction Or (List.map (self d) es) e
      end
  | Quant (q, bs, b) ->
      let bs = unfold_bounds top n d bs in
      Quant (q, bs, self (d + List.length bs) b) @@ e
  | Tquant (q, vs, b) ->
      Tquant (q, vs, self (d + List.length vs) b) @@ e
  | Choose (v, dom, b) ->
      Choose (v, Option.map (self d) dom, self (d + 1) b) @@ e
  | SetSt (v, dom, b) ->
      SetSt (v, self d dom, self (d + 1) b) @@ e
  | SetOf (b, bs) ->
      let bs = unfold_bounds top n d bs in
      SetOf (self (d + List.length bs) b, bs) @@ e
  | SetEnum es -> SetEnum (List.map (self d) es) @@ e
  | Product es -> Product (List.map (self d) es) @@ e
  | Tuple es -> Tuple (List.map (self d) es) @@ e
  | Fcn (bs, b) ->
      let bs = unfold_bounds top n d bs in
      Fcn (bs, self (d + List.length bs) b) @@ e
  | FcnApp (f, es) -> FcnApp (self d f, List.map (self d) es) @@ e
  | Arrow (a, b) -> Arrow (self d a, self d b) @@ e
  | Rect fs -> Rect (List.map (fun (l, f) -> (l, self d f)) fs) @@ e
  | Record fs -> Record (List.map (fun (l, f) -> (l, self d f)) fs) @@ e
  | Except (f, xs) ->
      let xs = List.map begin fun (trail, res) ->
        let trail = List.map begin function
          | Except_dot s -> Except_dot s
          | Except_apply k -> Except_apply (self d k)
        end trail in
        (trail, self d res)
      end xs in
      Except (self d f, xs) @@ e
  | Dot (f, l) -> Dot (self d f, l) @@ e
  | Sub (m, a, v) -> Sub (m, self d a, self d v) @@ e
  | Tsub (m, a, v) -> Tsub (m, self d a, self d v) @@ e
  | Fair (m, a, v) -> Fair (m, self d a, self d v) @@ e
  | Case (arms, oth) ->
      Case (List.map (fun (c, r) -> (self d c, self d r)) arms,
            Option.map (self d) oth) @@ e
  | Sequent sq ->
      let rec spin d acc = function
        | [] -> (d, List.rev acc)
        | h :: hs ->
            let h = match h.core with
              | Fresh (x, shp, k, Bounded (dom, vis)) ->
                  Fresh (x, shp, k, Bounded (self d dom, vis)) @@ h
              | Fresh (_, _, _, Unbounded) | Flex _ -> h
              | Fact (f, vis, tm) -> Fact (self d f, vis, tm) @@ h
              | Defn _ -> refuse "definition among the hypotheses of an ASSUME"
              | FreshTuply _ -> refuse "tuple declarations are not supported"
            in
            spin (d + 1) (h :: acc) hs
      in
      let (d', hs) = spin d [] (Dq.to_list sq.context) in
      Sequent { context = Dq.of_list hs ; active = self d' sq.active } @@ e
  | At _ -> refuse "the symbol @ is not supported"
  | Bang _ -> refuse "subexpression references are not supported"
  | QuantTuply _ | ChooseTuply _ | SetStTuply _ | SetOfTuply _ | FcnTuply _ ->
      refuse "tuple declarations are not supported"

and unfold_bounds top n d (bs : bounds) : bounds =
  List.map begin fun (v, k, dom) ->
    match dom with
    | Domain dm -> (v, k, Domain (unfold top n d dm))
    | No_domain -> (v, k, No_domain)
    | Ditto -> assert false
  end (unditto bs)

let make_top (cx : hyp Dq.dq) : top =
  let hyps = Array.of_list (Dq.to_list cx) in
  let rec top = lazy {
    hyps = hyps ;
    bodies = Array.mapi begin fun p h ->
      lazy begin match h.core with
        | Defn ({core = Operator (_, b) | Bpragma (_, b, _)}, _, _, _) ->
            (* Every node of the unfolded body has been visited by
               [unfold] or paid for as part of a copy, so that the fuel
               spent is at least the size of the body. *)
            let top = Lazy.force top in
            let before = top.fuel in
            let b = unfold top p 0 b in
            Some (b, before - top.fuel)
        | _ -> None
      end
    end hyps ;
    fuel = max_unfold_nodes ;
  } in
  Lazy.force top


(****************************************************************************)
(* Environments                                                             *)
(****************************************************************************)

(* An unfolded expression lives in the first [n] hypotheses of the
   obligation followed by the local hypotheses [loc] (innermost first):
   binders that were crossed, declarations and facts of a nested sequent. *)
type env = {
  top : top ;
  n : int ;
  loc : hyp list ;
}

let rigid_hyp (v : Util.hint) : hyp = Fresh (v, Shape_expr, Constant, Unbounded) @@ v
let flex_hyp (v : Util.hint) : hyp = Flex v @@ v
let param_hyp ((v, shp) : Util.hint * shape) : hyp =
  Fresh (v, shp, Unknown, Unbounded) @@ v

(* [bs] is given outermost first *)
let push (env : env) (bs : hyp list) : env =
  { env with loc = List.rev_append bs env.loc }

let nloc env = List.length env.loc

let cx_of (env : env) : hyp Dq.dq =
  let cx = ref Dq.empty in
  for p = 0 to env.n - 1 do cx := Dq.snoc !cx env.top.hyps.(p) done;
  Dq.append_list !cx (List.rev env.loc)

let show (env : env) (e : expr) : string =
  try
    let s = Format.asprintf "@[<hov2>%a@]" (Fmt.pp_print_expr (cx_of env, Ctx.dot)) e in
    if String.length s > 1500 then String.sub s 0 1500 ^ " ..." else s
  with
  | (Util.Internal_timeout | Stack_overflow | Out_of_memory) as e -> raise e
  | _ -> "<formula that cannot be printed>"

(* the hypothesis that the index [m] denotes, with its position in the
   obligation's context if it is not local *)
let lookup (env : env) (m : int) : hyp * int option =
  let k = nloc env in
  if m <= 0 then refuse "internal error: non-positive index"
  else if m <= k then (List.nth env.loc (m - 1), None)
  else begin
    let p = env.n - (m - k) in
    if p < 0 then refuse "internal error: dangling index";
    (env.top.hyps.(p), Some p)
  end

let rigid_bounds (bs : bounds) : hyp list =
  List.map (fun (v, _, _) -> rigid_hyp v) bs

let bound_domains (bs : bounds) : expr list =
  List.filter_map begin fun (_, _, dom) ->
    match dom with
    | Domain d -> Some d
    | No_domain -> None
    | Ditto -> refuse "internal error: ditto"
  end bs

(* [parts e]: the immediate subexpressions of the unfolded expression [e],
   each with the local hypotheses (outermost first) in whose scope it is.
   Refuses the constructs that unfolding should have removed. *)
let parts (e : expr) : (hyp list * expr) list =
  let plain es = List.map (fun e -> ([], e)) es in
  match e.core with
  | Ix _ | Internal _ | Opaque _ | String _ | Num _ -> []
  | Apply (op, args) -> plain (op :: args)
  | Lambda (vs, b) -> [ (List.map param_hyp vs, b) ]
  | If (a, b, c) -> plain [a ; b ; c]
  | List (_, es) -> plain es
  | Quant (_, bs, b) -> plain (bound_domains bs) @ [ (rigid_bounds bs, b) ]
  | Tquant (_, vs, b) -> [ (List.map flex_hyp vs, b) ]
  | Choose (v, dom, b) ->
      plain (match dom with None -> [] | Some d -> [d]) @ [ ([rigid_hyp v], b) ]
  | SetSt (v, dom, b) -> [ ([], dom) ; ([rigid_hyp v], b) ]
  | SetOf (b, bs) -> plain (bound_domains bs) @ [ (rigid_bounds bs, b) ]
  | Fcn (bs, b) -> plain (bound_domains bs) @ [ (rigid_bounds bs, b) ]
  | SetEnum es | Product es | Tuple es -> plain es
  | FcnApp (f, es) -> plain (f :: es)
  | Arrow (a, b) -> plain [a ; b]
  | Rect fs | Record fs -> plain (List.map snd fs)
  | Except (f, xs) ->
      let of_x (trail, res) =
        List.filter_map (function
          | Except_dot _ -> None
          | Except_apply k -> Some k) trail @ [res]
      in
      plain (f :: List.concat (List.map of_x xs))
  | Dot (f, _) -> plain [f]
  | Sub (_, a, v) | Tsub (_, a, v) | Fair (_, a, v) -> plain [a ; v]
  | Case (arms, oth) ->
      plain (List.concat (List.map (fun (c, r) -> [c ; r]) arms)
             @ (match oth with None -> [] | Some o -> [o]))
  | Sequent sq ->
      let rec spin prefix acc = function
        | [] -> List.rev ((List.rev prefix, sq.active) :: acc)
        | h :: hs ->
            let acc = match h.core with
              | Fresh (_, _, _, Bounded (dom, _)) -> (List.rev prefix, dom) :: acc
              | Fact (f, _, _) -> (List.rev prefix, f) :: acc
              | Fresh (_, _, _, Unbounded) | Flex _ -> acc
              | Defn _ | FreshTuply _ -> refuse "unsupported hypothesis in an ASSUME"
            in
            spin (h :: prefix) acc hs
      in
      spin [] [] (Dq.to_list sq.context)
  | Parens _ | With _ | Let _ | At _ | Bang _
  | QuantTuply _ | ChooseTuply _ | SetStTuply _ | SetOfTuply _ | FcnTuply _ ->
      refuse "internal error: expression is not unfolded"

(* Does one of the local hypotheses number [lo + 1] to [hi] of the context
   of [e] (counted from the innermost one, which is number 1) occur in [e]? *)
let occurs_range (lo : int) (hi : int) (e : expr) : bool =
  let rec go d e = match e.core with
    | Ix m -> d + lo < m && m <= d + hi
    | _ -> List.exists (fun (bs, c) -> go (d + List.length bs) c) (parts e)
  in
  go 0 e

(* Does one of the [k] innermost local hypotheses of the context of [e]
   occur in [e]? *)
let occurs_locals (k : int) (e : expr) : bool = occurs_range 0 k e

(* [lower k e]: [e] moved out of the scope of its [k] innermost local
   hypotheses, if it does not mention them. *)
let lower (k : int) (e : expr) : expr option =
  if k = 0 then Some e
  else if occurs_locals k e then None
  else Some (Subst.app_expr (Subst.shift (- k)) e)

(* [lower_under k j e]: [e] with the [j] local hypotheses that come just
   outside its [k] innermost ones removed from its context, if it does not
   mention them.  The [k] innermost ones stay. *)
let lower_under (k : int) (j : int) (e : expr) : expr option =
  if j = 0 then Some e
  else if k = 0 then lower j e
  else if occurs_range k (k + j) e then None
  else Some (Subst.app_expr (Subst.bumpn k (Subst.shift (- j))) e)

let lift (k : int) (e : expr) : expr =
  if k = 0 then e else Subst.app_expr (Subst.shift k) e

(* The positions (in the obligation's context) of the hypotheses that
   occur in the unfolded expression [e]. *)
let tops (env : env) (e : expr) : IntSet.t =
  let k = nloc env in
  let acc = ref IntSet.empty in
  let rec go d e = match e.core with
    | Ix m ->
        if m > d + k then begin
          let p = env.n - (m - d - k) in
          if p < 0 then refuse "internal error: dangling index";
          acc := IntSet.add p !acc
        end
    | _ -> List.iter (fun (bs, c) -> go (d + List.length bs) c) (parts e)
  in
  go 0 e;
  !acc

(* design 1.4: no parameter of level State, Action, Temporal or of unknown
   level occurs in [e] *)
let param_free (env : env) (e : expr) : unit =
  IntSet.iter begin fun p ->
    match env.top.hyps.(p).core with
    | Fresh (nm, _, (State | Action | Temporal | Unknown), _) ->
        refuse "the formula mentions the parameter %s, which is not a constant \
                (an instance of it could mention the witness variable)" nm.core
    | Fresh (_, _, Constant, _) | Flex _ -> ()
    | _ -> refuse "internal error: unexpected reference"
  end (tops env e)


(****************************************************************************)
(* Strict levels (design 1.1)                                               *)
(****************************************************************************)

let is_const_builtin (b : B.builtin) : bool =
  match b with
  | B.TRUE | B.FALSE | B.Implies | B.Equiv | B.Conj | B.Disj
  | B.Neg | B.Eq | B.Neq
  | B.STRING | B.BOOLEAN | B.SUBSET | B.UNION | B.DOMAIN
  | B.Subseteq | B.Mem | B.Notmem | B.Setminus | B.Cap | B.Cup
  | B.Nat | B.Int | B.Real | B.Plus | B.Minus | B.Uminus
  | B.Times | B.Ratio | B.Quotient | B.Remainder | B.Exp
  | B.Infinity | B.Lteq | B.Lt | B.Gteq | B.Gt | B.Divides
  | B.Range
  | B.Seq | B.Len | B.BSeq | B.Cat | B.Append | B.Head
  | B.Tail | B.SubSeq | B.SelectSeq -> true
  | B.Prime | B.StrongPrime | B.Leadsto | B.ENABLED | B.UNCHANGED | B.Cdot
  | B.Actplus | B.Box _ | B.Diamond
  | B.OneArg | B.Extend | B.Print | B.PrintT | B.Assert
  | B.JavaTime | B.TLCGet | B.TLCSet | B.Permutations
  | B.SortSeq | B.RandomElement | B.Any | B.ToString
  | B.Unprimable | B.Irregular -> false

(* builtin identifiers that are constants (as opposed to operators) *)
let is_const_symbol (b : B.builtin) : bool =
  match b with
  | B.TRUE | B.FALSE | B.STRING | B.BOOLEAN
  | B.Nat | B.Int | B.Real | B.Infinity -> true
  | _ -> false

(* maximum of the levels; a formula cannot have both an action-level and a
   temporal-level part *)
let combine (ls : int list) : int =
  let m = List.fold_left max 0 ls in
  if m = 3 && List.mem 2 ls then
    refuse "an action-level expression occurs next to a temporal formula";
  m

let const_operator (env : env) (m : int) : (string * int) option =
  (* is the index [m] a declared CONSTANT operator (with parameters)?
     Its name and its number of parameters. *)
  match (fst (lookup env m)).core with
  | Fresh (nm, Shape_op k, Constant, _) -> Some (nm.core, k)
  | _ -> None

(* [slevel env e]: the level (0 constant, 1 state, 2 action, 3 temporal) of
   the unfolded expression [e] by the rules of TLA+ (Specifying Systems,
   section 17.2), or a refusal when [e] is not level-correct or contains
   something that this function does not know. *)
let rec slevel (env : env) (e : expr) : int =
  let lv = slevel env in
  match e.core with
  | Ix m ->
      begin match (fst (lookup env m)).core with
        | Flex _ -> 1
        | Fresh (nm, Shape_expr, k, _) ->
            begin match k with
              | Constant -> 0
              | State -> 1
              | Action -> 2
              | Temporal -> 3
              | Unknown -> refuse "the level of the identifier %s is unknown" nm.core
            end
        | Fresh (nm, Shape_op _, _, _) ->
            refuse "the operator %s occurs without arguments" nm.core
        | Defn (df, _, _, _) ->
            let nm = match df.core with
              | Recursive (nm, _) | Operator (nm, _)
              | Instance (nm, _) | Bpragma (nm, _, _) -> nm.core
            in
            refuse "the definition of %s cannot be unfolded" nm
        | Fact _ | FreshTuply _ ->
            refuse "internal error: unexpected reference"
      end
  | String _ | Num _ -> 0
  | Internal b ->
      if is_const_symbol b then 0
      else refuse "a builtin operator occurs without arguments"
  | Opaque s -> refuse "unknown identifier %s" s
  | Apply ({core = Opaque s}, [{core = Lambda (vs, b)}])
        when s = enabled_wrapper ->
      slevel_enabled_lambda env vs b
  | Apply ({core = Internal B.ENABLED}, [{core = Lambda (vs, b)}]) ->
      slevel_enabled_lambda env vs b
  | Apply ({core = Internal b}, args) -> slevel_builtin env b args
  | Apply ({core = Ix m}, args) ->
      begin match const_operator env m with
        | Some (nm, k) ->
            if k <> List.length args then
              refuse "the operator %s, declared with %d parameter(s), is \
                      applied to %d argument(s)" nm k (List.length args);
            let ls = List.map lv args in
            if List.mem 3 ls then
              refuse "the constant operator %s is applied to a temporal formula" nm;
            combine ls
        | None ->
            refuse "application of %s, which is not a declared CONSTANT operator"
              (hyp_name (fst (lookup env m)))
      end
  | Apply ({core = Opaque s}, _) when s = E_t.cdot_wrapper_name ->
      (* the intermediate form of \cdot: an action whose LAMBDA binds the
         intermediate state; the rules do not analyse it *)
      refuse "it contains a composition of actions (the operator cdot) of \
              an instantiated module, which the rules for temporal \
              quantifiers do not support"
  | Apply _ -> refuse "application that cannot be analysed"
  | If (a, b, c) -> combine [lv a ; lv b ; lv c]
  | List (_, es) -> combine (List.map lv es)
  | Quant (_, bs, b) ->
      let ds = List.map lv (bound_domains bs) in
      combine (slevel (push env (rigid_bounds bs)) b :: ds)
  | Tquant (_, vs, b) ->
      if slevel (push env (List.map flex_hyp vs)) b = 2 then
        refuse "the body of a temporal quantifier is an action-level formula";
      3
  | Choose (v, dom, b) ->
      let ds = match dom with None -> [] | Some d -> [lv d] in
      no_temporal "CHOOSE" (slevel (push env [rigid_hyp v]) b :: ds)
  | SetSt (v, dom, b) ->
      no_temporal "a set constructor" [slevel (push env [rigid_hyp v]) b ; lv dom]
  | SetOf (b, bs) ->
      no_temporal "a set constructor"
        (slevel (push env (rigid_bounds bs)) b :: List.map lv (bound_domains bs))
  | Fcn (bs, b) ->
      no_temporal "a function constructor"
        (slevel (push env (rigid_bounds bs)) b :: List.map lv (bound_domains bs))
  | SetEnum es | Product es | Tuple es -> combine (List.map lv es)
  | FcnApp (f, es) -> combine (List.map lv (f :: es))
  | Arrow (a, b) -> combine [lv a ; lv b]
  | Rect fs | Record fs -> combine (List.map (fun (_, f) -> lv f) fs)
  | Except _ | Case _ ->
      combine (List.map (fun (_, c) -> lv c) (parts e))
  | Dot (f, _) -> lv f
  | Sub (_, a, v) ->
      sub_levels env a v;
      2
  | Tsub (_, a, v) ->
      sub_levels env a v;
      3
  | Fair (_, v, a) ->  (* the subscript comes first in [Fair] *)
      sub_levels env a v;
      3
  | Sequent _ ->
      combine (List.map (fun (bs, c) -> slevel (push env bs) c) (parts e))
  | Lambda _ -> refuse "a LAMBDA expression occurs outside of an application"
  | Parens _ | With _ | Let _ | At _ | Bang _
  | QuantTuply _ | ChooseTuply _ | SetStTuply _ | SetOfTuply _ | FcnTuply _ ->
      refuse "internal error: expression is not unfolded"

and no_temporal what ls =
  if List.mem 3 ls then refuse "a temporal formula occurs inside %s" what;
  combine ls

and sub_levels env a v =
  if slevel env a > 2 then
    refuse "the action of [A]_v, <<A>>_v, WF_v(A) or SF_v(A) is a temporal formula";
  if slevel env v > 1 then
    refuse "the subscript of [A]_v, <<A>>_v, WF_v(A) or SF_v(A) is not a state function"

(* The form that the instantiation of a module gives to `ENABLED`:
   `$EnabledWrapper(LAMBDA vs :  b)` means `\E vs :  ENABLED b` (see
   `Expr.Action`), where the parameters `vs` stand for the primed variables
   of the instantiated module.  If no prime is left in `b`, the value of the
   expression depends on the current state only.  A body of level 2 still
   contains a prime (of an expression that was substituted for a constant,
   or given to a parameter of the definition).  The expression is a state
   predicate then too, but it is refused: the rules do not rely on that
   reading, and `BY ... DEF` of the definition writes it with `ENABLED`
   itself, which is accepted. *)
and slevel_enabled_lambda env vs b =
  if List.exists (fun (_, shp) -> shp <> Shape_expr) vs then
    refuse "unsupported form of ENABLED";
  let env = push env (List.map (fun (v, _) -> rigid_hyp v) vs) in
  let l = slevel env b in
  if l > 2 then refuse "ENABLED is applied to a temporal formula";
  if l > 1 then
    refuse "an ENABLED formula of an instantiated module contains a prime \
            of an argument or of a substituted expression (cite the \
            definitions that contain the ENABLED, or the WF or SF, with DEF)";
  1

and slevel_builtin env (b : B.builtin) (args : expr list) : int =
  let lv = slevel env in
  match b, args with
  | B.Prime, [a] ->
      if lv a > 1 then refuse "a prime is applied to an action or a temporal formula";
      2
  | B.UNCHANGED, [a] ->
      if lv a > 1 then refuse "UNCHANGED is applied to an action or a temporal formula";
      2
  | B.ENABLED, [a] ->
      if lv a > 2 then refuse "ENABLED is applied to a temporal formula";
      1
  | B.Cdot, [a ; c] ->
      if lv a > 2 || lv c > 2 then refuse "\\cdot is applied to a temporal formula";
      2
  | (B.Box true | B.Diamond), [a] ->
      if lv a = 2 then refuse "[] or <> is applied to an action-level formula";
      3
  | B.Leadsto, [a ; c] ->
      if lv a = 2 || lv c = 2 then refuse "~> is applied to an action-level formula";
      3
  | B.Actplus, _ -> refuse "the operator -+-> is not supported"
  | B.Unprimable, [a] ->
      (* mark left by a WITNESS step on its witness; it is the identity on
         constants, the only case in which its meaning is clear *)
      if lv a > 0 then
        refuse "a WITNESS step has introduced a witness that is not a constant";
      0
  | _, _ ->
      if is_const_builtin b then begin
        (* a builtin constant applied to arguments, or a builtin operator
           applied to the wrong number of arguments, is not an expression *)
        if args = [] then refuse "a builtin operator is applied to no arguments";
        check_builtin_arity b (List.length args);
        combine (List.map lv args)
      end
      else refuse "the builtin operator %s is not supported" (B.builtin_to_string b)

let level_at_most (env : env) (what : string) (k : int) (e : expr) : unit =
  let l =
    try slevel env e
    with Refuse msg -> refuse "%s@ @[%s@]@ cannot be analysed: %s" what (show env e) msg
  in
  if l > k then
    refuse "%s@ @[%s@]@ must be %s, but it is %s" what (show env e)
      (match k with
       | 0 -> "a constant"
       | 1 -> "a state function (no primes, no temporal operators)"
       | _ -> "an action (no temporal operators)")
      (match l with
       | 1 -> "a state-level expression"
       | 2 -> "an action-level expression"
       | _ -> "a temporal formula")


(****************************************************************************)
(* SI (design 1.2), WF (1.3), SafePos (1.5)                                 *)
(****************************************************************************)

(* [si env e] returns iff the unfolded formula [e] is recognised as
   invariant under stuttering.  What it does, clause by clause:

   1. [e] is an ASSUME / PROVE.  It is accepted iff it declares only
      constants (one identifier per declaration), each domain is a
      state-level expression, and its assumptions and its conclusion are
      accepted in turn.  A declared variable, a STATE, ACTION or TEMPORAL
      parameter, a parameter of unknown level and a tuple declaration are
      refused here whatever the level of the sequent.
   2. [e] is anything else, of level at most 1 (`slevel`): accepted.  Its
      value depends on the first state of the behavior only.
   3. [e] has level 2: refused.
   4. [e] has level 3: accepted iff it is built by a Boolean connective, IF
      (with a state-level condition), CASE, [], <>, ~>, a rigid quantifier
      (with state-level domains) or a temporal quantifier from operands
      that are accepted in turn, or it is [][A]_v, WF or SF, which `slevel`
      has checked.  A TEMPORAL parameter and every other operator applied
      to a temporal formula are refused.

   Clause 1 is reached for a sequent that is [e] itself or an assumption
   or the conclusion of such a sequent, and for an operand of a formula of
   level 3 (clause 4).  It is NOT reached for a sequent that occurs in a
   formula of level at most 1 which is not itself a sequent, such as
   `S /\ TRUE` with S == ASSUME NEW VARIABLE z PROVE z = z (the default
   parser accepts the name of an ASSUME / PROVE as a formula): `slevel`
   gives a sequent the maximum of the levels of its domains, assumptions
   and conclusion, and clause 2 accepts the formula.  This is sound: a
   sequent all of whose parts have level at most 1 says, of the first
   state, that the conclusion follows from the assumptions for all values
   of what it declares; it is a state predicate, also if it declares a
   variable.  So clause 1 is stricter than invariance under stuttering
   requires for a sequent of level at most 1 (it refuses S itself, and
   accepts `S /\ TRUE`).  The restriction of clause 1 is needed for a
   sequent of level 3. *)
let rec si (env : env) (e : expr) : unit =
  match e.core with
  | Sequent sq ->
      (* A nested ASSUME / PROVE may only declare constants: in a temporal
         sequent, a declared variable is quantified over the variants of
         the SAME length of the behavior, which is not invariant under
         stuttering.  (See clause 1 above for the sequents of lower
         level.) *)
      let rec spin env = function
        | [] -> si env sq.active
        | h :: hs ->
            begin match h.core with
              | Fresh (_, _, Constant, Unbounded) -> ()
              | Fresh (nm, _, Constant, Bounded (dom, _)) ->
                  if slevel env dom > 1 then
                    refuse "the domain of %s is not a state-level expression" nm.core
              | Fresh (nm, _, _, _) ->
                  refuse "a nested ASSUME declares the parameter %s, \
                          which is not a constant" nm.core
              | Flex nm ->
                  refuse "a nested ASSUME declares the variable %s" nm.core
              | Fact (f, _, _) -> si env f
              | Defn _ | FreshTuply _ ->
                  refuse "unsupported hypothesis in a nested ASSUME"
            end;
            spin (push env [h]) hs
      in
      spin env (Dq.to_list sq.context)
  | _ ->
      let l = slevel env e in
      if l <= 1 then ()
      else if l = 2 then
        refuse "it is an action-level formula"
      else begin match e.core with
        | Apply ({core = Internal (B.Conj | B.Disj | B.Implies | B.Equiv | B.Neg)}, args) ->
            List.iter (si env) args
        | List (_, es) -> List.iter (si env) es
        | If (c, a, b) ->
            if slevel env c > 1 then refuse "the condition of an IF is a temporal formula";
            si env a; si env b
        | Case (arms, oth) ->
            List.iter (fun (c, r) -> si env c; si env r) arms;
            Option.iter (si env) oth
        | Apply ({core = Internal (B.Box true | B.Diamond | B.Leadsto)}, args) ->
            List.iter (si env) args
        | Tsub _ | Fair _ -> ()  (* [slevel] has checked the action and the subscript *)
        | Quant (_, bs, b) ->
            List.iter begin fun d ->
              if slevel env d > 1 then
                refuse "the domain of a quantifier is not a state-level expression"
            end (bound_domains bs);
            si (push env (rigid_bounds bs)) b
        | Tquant (_, vs, b) ->
            si (push env (List.map flex_hyp vs)) b
        | Ix m ->
            refuse "the TEMPORAL parameter %s stands for an arbitrary formula"
              (hyp_name (fst (lookup env m)))
        | _ ->
            refuse "it contains a temporal formula under an operator that is not \
                    a Boolean connective, a rigid quantifier or a temporal operator"
      end

(* [wf env e] returns iff every temporal quantifier in [e] has a body that
   is invariant under stuttering. *)
let rec wf (env : env) (e : expr) : unit =
  begin match e.core with
    | Tquant (_, vs, b) ->
        let envb = push env (List.map flex_hyp vs) in
        begin
          try si envb b
          with Refuse msg ->
            refuse "the body of the temporal quantifier@ @[%s@]@ is not invariant \
                    under stuttering (%s)" (show env e) msg
        end
    | _ -> ()
  end;
  List.iter (fun (bs, c) -> wf (push env bs) c) (parts e)

(* Does the index [i] occur in [e]? *)
let occurs (i : int) (e : expr) : bool =
  let rec go d e = match e.core with
    | Ix m -> m = i + d
    | _ -> List.exists (fun (bs, c) -> go (d + List.length bs) c) (parts e)
  in
  go 0 e

(* [safepos env i e]: every occurrence of the index [i] in [e] is at a
   position where it denotes the value of that variable in the CURRENT
   state: not under a prime, UNCHANGED, ENABLED, \cdot, [A]_v, a temporal
   operator, nor in an argument of an operator that is not a builtin
   constant operator or a declared CONSTANT operator. *)
let rec safepos (env : env) (i : int) (e : expr) : bool =
  if not (occurs i e) then true
  else match e.core with
    | Ix _ -> true
    | Apply ({core = Internal b}, args) ->
        is_const_builtin b
        && builtin_arity b = Some (List.length args) && args <> []
        && List.for_all (safepos env i) args
    | Apply ({core = Ix m}, args) ->
        begin match const_operator env m with
          | Some (_, k) -> k = List.length args && List.for_all (safepos env i) args
          | None -> false
        end
    | If _ | List _ | SetEnum _ | Product _ | Tuple _ | FcnApp _ | Arrow _
    | Rect _ | Record _ | Except _ | Dot _ | Case _
    | Quant _ | Choose _ | SetSt _ | SetOf _ | Fcn _ ->
        List.for_all begin fun (bs, c) ->
          safepos (push env bs) (i + List.length bs) c
        end (parts e)
    | _ -> false


(****************************************************************************)
(* Comparison                                                               *)
(****************************************************************************)

(* Equality of unfolded expressions that live in the same context, up to
   the names of bound identifiers and the symmetry of `=` and `#`. *)
let rec eq (e : expr) (f : expr) : bool =
  match e.core, f.core with
  | Ix m, Ix n -> m = n
  | Opaque p, Opaque q -> p = q
  | Internal b, Internal c -> b = c
  | String x, String y -> x = y
  | Num (i, j), Num (k, l) -> i = k && j = l
  | Apply ({core = Internal (B.Eq | B.Neq as b)}, [a1 ; a2]),
    Apply ({core = Internal c}, [b1 ; b2]) ->
      b = c && ((eq a1 b1 && eq a2 b2) || (eq a1 b2 && eq a2 b1))
  | Apply (p, es), Apply (q, fs) -> eq p q && eqs es fs
  | Lambda (us, a), Lambda (vs, b) ->
      List.length us = List.length vs
      && List.for_all2 (fun (_, s) (_, t) -> s = t) us vs
      && eq a b
  | If (a1, a2, a3), If (b1, b2, b3) -> eq a1 b1 && eq a2 b2 && eq a3 b3
  | List (q, es), List (r, fs) -> q = r && eqs es fs
  | Quant (q, bs, a), Quant (r, cs, b) -> q = r && eq_bounds bs cs && eq a b
  | Tquant (q, us, a), Tquant (r, vs, b) ->
      q = r && List.length us = List.length vs && eq a b
  | Choose (_, d1, a), Choose (_, d2, b) -> eq_opt d1 d2 && eq a b
  | SetSt (_, d1, a), SetSt (_, d2, b) -> eq d1 d2 && eq a b
  | SetOf (a, bs), SetOf (b, cs) -> eq_bounds bs cs && eq a b
  | Fcn (bs, a), Fcn (cs, b) -> eq_bounds bs cs && eq a b
  | SetEnum es, SetEnum fs -> eqs es fs
  | Product es, Product fs -> eqs es fs
  | Tuple es, Tuple fs -> eqs es fs
  | FcnApp (a, es), FcnApp (b, fs) -> eq a b && eqs es fs
  | Arrow (a1, a2), Arrow (b1, b2) -> eq a1 b1 && eq a2 b2
  | Rect fs, Rect gs | Record fs, Record gs ->
      List.length fs = List.length gs
      && List.for_all2 (fun (l, a) (m, b) -> l = m && eq a b) fs gs
  | Except (a, xs), Except (b, ys) ->
      let eq_point p q = match p, q with
        | Except_dot x, Except_dot y -> x = y
        | Except_apply x, Except_apply y -> eq x y
        | _ -> false
      in
      let eq_x (t1, r1) (t2, r2) =
        List.length t1 = List.length t2
        && List.for_all2 eq_point t1 t2 && eq r1 r2
      in
      eq a b && List.length xs = List.length ys && List.for_all2 eq_x xs ys
  | Dot (a, x), Dot (b, y) -> x = y && eq a b
  | Sub (m, a1, a2), Sub (n, b1, b2) -> m = n && eq a1 b1 && eq a2 b2
  | Tsub (m, a1, a2), Tsub (n, b1, b2) -> m = n && eq a1 b1 && eq a2 b2
  | Fair (m, a1, a2), Fair (n, b1, b2) -> m = n && eq a1 b1 && eq a2 b2
  | Case (arms1, o1), Case (arms2, o2) ->
      List.length arms1 = List.length arms2
      && List.for_all2 (fun (c1, r1) (c2, r2) -> eq c1 c2 && eq r1 r2) arms1 arms2
      && eq_opt o1 o2
  | Sequent s, Sequent t ->
      let hs = Dq.to_list s.context and gs = Dq.to_list t.context in
      List.length hs = List.length gs
      && List.for_all2 eq_hyp hs gs
      && eq s.active t.active
  | _ -> false

and eqs es fs =
  List.length es = List.length fs && List.for_all2 eq es fs

and eq_opt a b = match a, b with
  | None, None -> true
  | Some a, Some b -> eq a b
  | _ -> false

and eq_bounds bs cs =
  List.length bs = List.length cs
  && List.for_all2 begin fun (_, _, d1) (_, _, d2) ->
    match d1, d2 with
    | No_domain, No_domain -> true
    | Domain a, Domain b -> eq a b
    | _ -> false
  end bs cs

and eq_hyp h g = match h.core, g.core with
  | Fresh (_, s1, k1, d1), Fresh (_, s2, k2, d2) ->
      s1 = s2 && k1 = k2 && begin match d1, d2 with
        | Unbounded, Unbounded -> true
        | Bounded (a, _), Bounded (b, _) -> eq a b
        | _ -> false
      end
  | Flex _, Flex _ -> true
  | Fact (a, _, _), Fact (b, _, _) -> eq a b
  | _ -> false

let mem_eq (e : expr) (es : expr list) : bool = List.exists (eq e) es

(* the conjuncts of an unfolded formula (see [mk_junction]) *)
let conj (e : expr) : expr list =
  match e.core with
  | List (And, es) -> es
  | _ -> [e]

(* The readings of a formula as "antecedents => conclusion", from the
   formula itself (no antecedent) to the complete splitting:
     A => G   is the conclusion G under the conjuncts of A, and G is split
              in turn, so that A => (B => C) has the antecedents A, B and
              the conclusion C;
     ~F       is F => FALSE.
   Only the right-hand side of an implication is split, never A.

   These are identities of TLA+, also for operands that are not Boolean,
   in the semantics that tlapm uses (Isabelle/TLA+: `~F` and `F => FALSE`
   are both IF F THEN FALSE ELSE TRUE; `A => (B => C)` and `A /\ B => C`
   are both TRUE unless A and B are true, and then are "C is true").  So a
   formula is true at a behavior iff its conclusion is true whenever all
   its antecedents are, for each of these readings.  Every condition that
   a rule puts on "the antecedents" applies to all the antecedents of the
   reading that it uses. *)
let splittings (g : expr) : (expr list * expr) list =
  let rec spin ants g =
    (List.rev ants, g) ::
    begin match g.core with
      | Apply ({core = Internal B.Implies}, [a ; b]) ->
          spin (List.rev_append (conj a) ants) b
      | Apply ({core = Internal B.Neg}, [a]) ->
          spin (List.rev_append (conj a) ants) (Internal B.FALSE @@ g)
      | _ -> []
    end
  in
  spin [] g

(* the complete splitting *)
let split_goal (g : expr) : expr list * expr =
  List.nth (splittings g) (List.length (splittings g) - 1)


(****************************************************************************)
(* The obligation as seen by the rules                                      *)
(****************************************************************************)

type fact = {
  pos : int ;  (* position of the hypothesis in the context *)
  visible : bool ;
  tagged : bool ;  (* has the property [derived] *)
  raw : expr ;  (* as it is in the obligation, in the first [pos] hypotheses *)
  unf : (expr, string) result Lazy.t ;  (* unfolded, in the whole context *)
}

type view = {
  vtop : top ;
  size : int ;
  env0 : env ;  (* the whole context *)
  goal : expr ;  (* unfolded *)
  facts : fact list ;
}

(* A tuple declaration (PICK <<c, d>> \in S, TAKE, NEW with a tuple)
   declares several identifiers in one hypothesis, and its domain is an
   assumption that this module does not inspect.  No rule is applied to an
   obligation that has one in its context. *)
let refuse_tuply (h : hyp) =
  match h.core with
  | FreshTuply (nms, _) ->
      refuse "the context contains the tuple declaration <<%s>> (from PICK, \
              TAKE or NEW with a tuple), which the rules for temporal \
              quantifiers do not support"
        (String.concat ", " (List.map (fun (nm : Util.hint) -> nm.core) nms))
  | _ -> ()

let make_view (sq : sequent) : view =
  let top = make_top sq.context in
  let size = Array.length top.hyps in
  Array.iter refuse_tuply top.hyps;
  let facts = ref [] in
  Array.iteri begin fun p h ->
    match h.core with
    | Fact (e, vis, _) ->
        let unf = lazy begin
          try Ok (lift (size - p) (unfold top p 0 e))
          with Refuse msg -> Error msg
        end in
        facts := { pos = p ; visible = (vis = Visible) ; tagged = is_derived h ;
                   raw = e ; unf = unf } :: !facts
    | _ -> ()
  end top.hyps;
  let goal = match sq.active.core with
    | Sequent _ -> refuse "the goal is an ASSUME / PROVE"
    | _ ->
        begin
          try unfold top size 0 sq.active
          with Refuse msg -> refuse "the goal cannot be analysed: %s" msg
        end
  in
  { vtop = top ; size = size ; env0 = { top = top ; n = size ; loc = [] } ;
    goal = goal ; facts = List.rev !facts }

let fact_env (v : view) (f : fact) : env = { top = v.vtop ; n = f.pos ; loc = [] }

let show_fact (v : view) (f : fact) : string = show (fact_env v f) f.raw

(* the available facts: conjuncts of the visible facts, goal antecedents *)
let available (v : view) (antecedents : expr list) : expr list =
  let of_fact f =
    if not f.visible then []
    else match Lazy.force f.unf with
      | Ok e -> conj e
      | Error _ -> []
  in
  List.concat (List.map of_fact v.facts) @ antecedents

let has_avail (av : expr list) (e : expr) : bool =
  is_true e || mem_eq e av

(* [close_mp av]: the available facts [av] and what follows from them by
   modus ponens: the conjuncts of C for every implication `A => C` among
   them such that every conjunct of A is among them, repeatedly (a
   conjunct of C can be an implication in turn: `A => (B => C)`).

   Every element of the result is true of the current behavior if all
   elements of [av] are: `A => C` and the conjuncts of A are true of it,
   hence C.  Only what has been obtained before is used to fire an
   implication (least fixpoint): `P => P` yields nothing.  The antecedent
   of an implication is never split or assumed.

   Used by the first form of EEIntro only, whose facts are needed for the
   current behavior and nothing else. *)
let close_mp (av : expr list) : expr list =
  let implications es =
    List.filter_map begin fun e ->
      match e.core with
      | Apply ({core = Internal B.Implies}, [a ; c]) -> Some (conj a, c)
      | _ -> None
    end es
  in
  let rec loop av pending =
    let (fire, wait) =
      List.partition (fun (ants, _) -> List.for_all (has_avail av) ants) pending in
    match fire with
    | [] -> av
    | _ ->
        (* each implication is fired once; the new ones are subformulas
           of the fired ones: the loop terminates *)
        let news = List.concat (List.map (fun (_, c) -> conj c) fire) in
        loop (av @ news) (wait @ implications news)
  in
  loop av (implications av)

(* CleanCtx (design section 2): every assumption of the context is
   invariant under stuttering and well formed; every domain of a
   declaration is a state-level expression. *)
let check_assumptions ~(need_si : bool) (v : view) : unit =
  List.iter begin fun f ->
    if not f.tagged then begin
      let env = fact_env v f in
      let complain what msg =
        refuse "the context contains the %s assumption@ @[%s@]@ %s: %s.@ \
                (A fact proved in the current proof, or a theorem, would be \
                accepted; an assumption is not, because it is known only for \
                the current behavior.)"
          (if f.visible then "usable" else "hidden") (show_fact v f) what msg
      in
      let e =
        try unfold v.vtop f.pos 0 f.raw
        with Refuse msg -> complain "which cannot be analysed" msg
      in
      begin
        try wf env e
        with Refuse msg -> complain "which is not well formed" msg
      end;
      if need_si then begin
        try si env e
        with Refuse msg ->
          complain "which is not invariant under stuttering" msg
      end
    end
  end v.facts;
  (* Every kind of hypothesis is either inspected or refused: a `Fact` is
     inspected above; the domain of a bounded declaration is an assumption
     too (`c \in S`); a tuple declaration is refused; a declaration without
     domain and a definition assert nothing (a definition is inspected
     where it is used, by unfolding). *)
  Array.iteri begin fun p h ->
    match h.core with
    | Fresh (nm, _, _, Bounded (dom, _)) ->
        let env = { top = v.vtop ; n = p ; loc = [] } in
        begin
          try
            let dom = unfold v.vtop p 0 dom in
            wf env dom;
            if need_si && slevel env dom > 1 then
              refuse "it is not a state-level expression"
          with Refuse msg ->
            refuse "the domain@ @[%s@]@ of the declaration of %s in the context \
                    cannot be accepted: %s" (show env dom) nm.core msg
        end
    | FreshTuply _ -> refuse_tuply h
    | Fresh (_, _, _, Unbounded) | Flex _ | Defn _ | Fact _ -> ()
  end v.vtop.hyps

let clean_ctx (v : view) : unit = check_assumptions ~need_si:true v
let wf_ctx (v : view) : unit = check_assumptions ~need_si:false v

let check_wf (v : view) (what : string) (e : expr) : unit =
  try wf v.env0 e
  with Refuse msg ->
    refuse "%s@ @[%s@]@ is not well formed: %s" what (show v.env0 e) msg

let check_si (v : view) (what : string) (e : expr) : unit =
  try si v.env0 e
  with Refuse msg ->
    refuse "%s@ @[%s@]@ is not invariant under stuttering: %s" what (show v.env0 e) msg


(****************************************************************************)
(* Sequent facts                                                            *)
(****************************************************************************)

(* A visible fact
     ASSUME P1, ..., Pj, NEW VARIABLE x1, ..., xk, H1, ..., Hm PROVE C
   in normal form: the hypotheses are the conjuncts of the Hi, and those of
   A when C is `A => C'`; the conclusion is C' (or C).  They live in the
   context of the obligation extended with x1 ... xk.

   The leading hypotheses P1 ... Pj (j is usually 0) are what a lemma of an
   instantiated module gets in front of its own hypotheses when that module
   has an ASSUME.  They are in the scope of no xi, so they cannot mention
   them; [lead] has their conjuncts, in the context of the obligation.
   Meaning of the fact at a behavior s: if P1 ... Pj hold at s, then for
   all values of the xi (behaviors that differ from s only by x1 ... xk)
   the Hi imply C.  A rule uses the fact at some behavior t (the current
   one, or the one where the eliminated variables have their values) and
   must know that the Pi hold at t.  This is what it already has to know
   of a side hypothesis, a hypothesis Hi that does not mention the xi: so
   the Pi are accepted on the same condition, to be available (usable
   facts or goal antecedents), and the conditions that the rule puts on
   the assumptions of the context and on the antecedents are the ones
   that make an available fact that does not mention the xi hold at t.
   A leading hypothesis is not matched with anything else (a conjunct of
   the quantified formula, for instance). *)
type seqfact = {
  sfact : fact ;
  lead : expr list ;
  xs : Util.hint list ;
  shyps : expr list ;
  concl : expr ;
}

let sequent_fact (f : fact) : (seqfact, string) result =
  match Lazy.force f.unf with
  | Error msg -> Error ("it cannot be analysed: " ^ msg)
  | Ok {core = Sequent sq} ->
      (* the j-th hypothesis of the sequent is in the scope of the j - 1
         hypotheses before it, facts included; a fact is never referred to *)
      let dangling = Error "internal error: reference to a hypothesis" in
      let rec leading j acc = function
        | {core = Fact (h, _, _)} :: hs ->
            begin match lower j h with
              | Some h -> leading (j + 1) (List.rev_append (conj h) acc) hs
              | None -> dangling
            end
        | hs -> Ok (j, List.rev acc, hs)
      in
      let rec flexes acc = function
        | {core = Flex x} :: hs -> flexes (x :: acc) hs
        | hs -> (List.rev acc, hs)
      in
      let declares_variable hs =
        List.exists (fun h -> match h.core with Flex _ -> true | _ -> false) hs in
      begin match leading 0 [] (Dq.to_list sq.context) with
      | Error msg -> Error msg
      | Ok (j, lead, rest) ->
      let (xs, rest) = flexes [] rest in
      let k = List.length xs in
      if xs = [] then begin
        match rest with
        | ({core = Fresh (nm, _, _, _)} :: _) when declares_variable rest ->
            Error (Printf.sprintf
              "it declares %s before the declaration of its variables \
               (NEW VARIABLE); only hypotheses may come before them.  \
               Restate it for the value of %s at hand as a step of the \
               current proof, of the form ASSUME NEW VARIABLE x PROVE \
               F => G, prove that step from this fact, and cite the step"
              nm.core nm.core)
        | _ -> Error "it does not declare variables (NEW VARIABLE) first"
      end else begin
        (* a hypothesis after the variables: out of the scope of the [l]
           facts before it, then of the [j] leading hypotheses *)
        let settle l h =
          match lower l h with
          | None -> None
          | Some h -> lower_under k j h
        in
        let rec hyps l acc = function
          | [] -> Ok (l, List.rev acc)
          | {core = Fact (h, _, _)} :: hs ->
              begin match settle l h with
                | Some h -> hyps (l + 1) (List.rev_append (conj h) acc) hs
                | None -> dangling
              end
          | _ ->
              Error "it declares something else than variables (NEW VARIABLE) \
                     before its assumptions"
        in
        match hyps 0 [] rest with
        | Error msg -> Error msg
        | Ok (m, hs) ->
            begin match settle m sq.active with
              | None -> dangling
              | Some c ->
                  let (ants, c) = split_goal c in
                  Ok { sfact = f ; lead = lead ; xs = xs ;
                       shyps = hs @ ants ; concl = c }
            end
      end
      end
  | Ok _ -> Error "it is not an ASSUME / PROVE"

let is_sequent (f : fact) : bool =
  match Lazy.force f.unf with
  | Ok {core = Sequent _} -> true
  | _ -> false

(* the candidates for the fact S of the rules: visible, proved sequents *)
let sequent_facts (v : view) : seqfact list * string list =
  let notes = ref [] in
  let note f msg =
    notes := Format.asprintf "the fact@ @[%s@]@ cannot be used: %s"
               (show_fact v f) msg :: !notes
  in
  let sfs = List.filter_map begin fun f ->
    if not (f.visible && is_sequent f) then None
    else if not f.tagged then begin
      note f "it is an assumption, not a proved step or a theorem";
      None
    end else match sequent_fact f with
      | Ok sf -> Some sf
      | Error msg -> note f msg; None
  end v.facts in
  (sfs, List.rev !notes)

let env_xs (v : view) (xs : Util.hint list) : env = push v.env0 (List.map flex_hyp xs)

(* a hypothesis of S that does not mention the variables of S and is an
   available fact *)
let side_hyp (av : expr list) (k : int) (h : expr) : bool =
  match lower k h with
  | Some h -> has_avail av h
  | None -> false

(* a leading hypothesis of S (see [seqfact]) that is not available *)
let missing_lead (av : expr list) (sf : seqfact) : expr option =
  List.find_opt (fun h -> not (has_avail av h)) sf.lead

let lead_reason (shown : string) : string =
  Format.asprintf
    "its hypothesis@ @[%s@],@ which comes before the declaration of its \
     variables, is not a usable fact (or goal antecedent): cite the fact \
     that provides it (for a lemma of an instantiated module, the \
     assumption of that module)" shown

let first_some (f : 'a -> 'b option) (xs : 'a list) : 'b option =
  List.fold_left (fun acc x -> match acc with Some _ -> acc | None -> f x) None xs

let join_reasons (rs : string list) : string =
  let rs = List.filter (fun r -> r <> "") rs in
  let n = List.length rs in
  let rec take i = function
    | x :: xs when i > 0 -> x :: take (i - 1) xs
    | _ -> []
  in
  let rs = if n > 6 then take 6 rs @ ["..."] else rs in
  String.concat "\n" (List.map (fun r -> "- " ^ r) rs)


(****************************************************************************)
(* Witnesses that are variables (R-EEI-var, R-AAE)                          *)
(****************************************************************************)

(* the declared variables of the context that do not occur in [e] *)
let fresh_variables (v : view) (e : expr) : int list =
  let fv = tops v.env0 e in
  let acc = ref [] in
  Array.iteri begin fun p h ->
    match h.core with
    | Flex _ when not (IntSet.mem p fv) -> acc := p :: !acc
    | _ -> ()
  end v.vtop.hyps;
  !acc  (* innermost declarations first *)

(* the lists of [k] pairwise distinct elements of [cands] *)
let rec injections (k : int) (cands : int list) : int list list =
  if k = 0 then [[]]
  else
    List.concat (List.map begin fun c ->
      List.map (fun rest -> c :: rest)
        (injections (k - 1) (List.filter (fun c' -> c' <> c) cands))
    end cands)

let max_witness_candidates = 5000

(* [instantiate v body ps]: [body], which is in the scope of [k] bound
   variables, with these variables replaced by the declared variables at the
   positions [ps] (in the order of declaration of the bound variables) *)
let instantiate (v : view) (body : expr) (ps : int list) : expr =
  let args = List.map (fun p -> Ix (v.size - p) @@ body) ps in
  let sub = List.fold_left Subst.ssnoc (Subst.shift 0) args in
  Subst.app_expr sub body

let var_name (v : view) (p : int) : string = hyp_name v.vtop.hyps.(p)

let show_witness (v : view) (xs : Util.hint list) (ps : int list) : string =
  String.concat ", "
    (List.map2 (fun x p -> x.core ^ " <- " ^ var_name v p) xs ps)

(* Searches declared variables [ps] such that [accept (body[ps/xs])].
   The variables are pairwise distinct and do not occur in [quant] (the
   quantified formula, unfolded).

   The verdict on a list [ps] is, as it has always been, the test
   [accept] applied to the instance of the WHOLE body, computed by
   substitution; and before that test [ps] is checked again to be made of
   pairwise distinct variables that do not occur in [quant].  The rest of
   this function only chooses which lists to try, and in which order: it
   cannot make a list acceptable.  It prunes with two necessary
   conditions for [accept]:
   - [targets]: formulas of the context of the obligation such that every
     declared variable that occurs in an accepted instance occurs in one of
     them.  A bound variable that occurs in the body can therefore only be
     replaced by a variable that occurs in a target.
   - [pieces]: subformulas of the body, each with a test that its instance
     passes whenever the instance of the body is accepted.  The bound
     variables are chosen one by one, and a piece is tested as soon as all
     the bound variables that it mentions are chosen.
   At most [max_witness_candidates] tests are made. *)
let find_witness (v : view) (quant : expr) (xs : Util.hint list) (body : expr)
      ~(targets : expr list) ~(pieces : (expr * (expr -> bool)) list)
      (accept : expr -> bool) : int list option =
  let k = List.length xs in
  let cands = fresh_variables v quant in
  let in_targets =
    List.fold_left (fun acc t -> IntSet.union acc (tops v.env0 t))
      IntSet.empty targets in
  (* the bound variable number [j] (0 for the first one of the quantifier)
     has the index [k - j] in the body *)
  let mentions e j = occurs (k - j) e in
  let cands_for =
    Array.init k begin fun j ->
      if mentions body j then List.filter (fun p -> IntSet.mem p in_targets) cands
      else cands
    end in
  (* a piece is tested when its last bound variable is chosen *)
  let pieces = List.filter_map begin fun (c, test) ->
    let js = List.filter (mentions c) (List.init k (fun j -> j)) in
    match List.rev js with
    | [] -> None
    | last :: _ -> Some (last, c, test)
  end pieces in
  let tests = ref 0 in
  let tick () =
    incr tests;
    if !tests > max_witness_candidates then
      refuse "the search for witness variables was given up after %d attempts \
              (%d declared variables for %d bound variables)"
        max_witness_candidates (List.length cands) k
  in
  let admissible ps =
    List.length ps = k
    && List.for_all (fun p -> List.mem p cands) ps
    && List.for_all (fun p -> List.length (List.filter (fun q -> q = p) ps) = 1) ps
  in
  let rec search j chosen (* innermost choice first *) =
    if j = k then begin
      let ps = List.rev chosen in
      tick ();
      if admissible ps && accept (instantiate v body ps) then Some ps else None
    end else
      first_some begin fun p ->
        if List.mem p chosen then None
        else begin
          let chosen = p :: chosen in
          (* the variables that are not chosen yet do not occur in the
             pieces tested here: any variable can stand for them *)
          let ps = List.rev chosen @ List.init (k - j - 1) (fun _ -> p) in
          let ok =
            List.for_all begin fun (last, c, test) ->
              last <> j || (tick (); test (instantiate v c ps))
            end pieces
          in
          if ok then search (j + 1) chosen else None
        end
      end cands_for.(j)
  in
  search 0 []


(****************************************************************************)
(* The rules                                                                *)
(****************************************************************************)

(* A rule returns a description of how it applies, or raises [Refuse]. *)

let quantifier_name = function Exists -> "\\EE" | Forall -> "\\AA"

let expect_tquant (v : view) (q : quantifier) (g : expr) : Util.hint list * expr =
  match g.core with
  | Tquant (q', xs, body) when q' = q -> (xs, body)
  | _ ->
      refuse "the goal@ @[%s@]@ is not of the form %s x : F (possibly after \
              an implication A => ...)" (show v.env0 g) (quantifier_name q)

(* R-EEI-var: goal `\EE x : F`; the conjuncts of F[v/x] are available facts
   for declared variables v, pairwise distinct, that do not occur in
   `\EE x : F`.  Sound in any context (R1, Lemma C).

   The rule needs F[v/x] to be true of the current behavior sigma (the
   behavior that has the values of v for x then satisfies F, because v
   does not occur in `\EE x : F`).  The usable facts are true of sigma, and
   the goal antecedents are assumed of sigma; so is everything that
   follows from them by modus ponens ([close_mp]).  A usable fact
   `A => F(v)` thus proves the goal `A => \EE x : F(x)`: no condition is put
   on the antecedents in this form of the rule. *)
let rule_eei_var (v : view) : string =
  let (ants, g0) = split_goal v.goal in
  let (xs, body) = expect_tquant v Exists g0 in
  let av = close_mp (available v ants) in
  let accept inst = List.for_all (has_avail av) (conj inst) in
  (* every conjunct of an accepted instance is an available fact (or
     TRUE, which mentions no variable) *)
  let pieces = List.map (fun c -> (c, has_avail av)) (conj body) in
  match find_witness v g0 xs body ~targets:av ~pieces accept with
  | Some ps ->
      param_free (env_xs v xs) body;
      check_wf v "the goal" g0;
      Format.asprintf "variable witness %s" (show_witness v xs ps)
  | None ->
      (* explain with the best candidate *)
      let cands = fresh_variables v g0 in
      let k = List.length xs in
      let missing ps =
        List.filter (fun c -> not (has_avail av c)) (conj (instantiate v body ps))
      in
      let rec count i acc =
        if i = k || acc > max_witness_candidates then acc
        else count (i + 1) (acc * (List.length cands - i)) in
      let best =
        if count 0 1 > max_witness_candidates then None
        else
          List.fold_left begin fun acc ps ->
            let m = missing ps in
            match acc with
            | Some (_, m') when List.length m' <= List.length m -> acc
            | _ -> Some (ps, m)
          end None (injections k cands)
      in
      begin match best with
        | Some (ps, c :: _) ->
            refuse "no declared variables can replace the bound variables so \
                    that every conjunct of the body is a usable fact or a goal \
                    antecedent (or the conclusion of a usable implication whose \
                    antecedents are); for instance, with %s the conjunct@ @[%s@]@ is not \
                    among them.@ (A witness must be a declared VARIABLE that does not \
                    occur in the goal formula, even through definitions.)"
              (show_witness v xs ps) (show v.env0 c)
        | _ ->
            refuse "no declared variable is available as a witness: a witness \
                    must be a declared VARIABLE that does not occur in the goal \
                    formula, even through definitions"
      end

(* a hypothesis of the form `[](xi = t)` or `[](t = xi)`, with xi one of the
   [k] variables of the sequent and t not mentioning them: (i, t) with t in
   the context of the obligation *)
let boxed_equation (k : int) (h : expr) : (int * expr) option =
  match h.core with
  | Apply ({core = Internal (B.Box true)},
           [{core = Apply ({core = Internal B.Eq}, [a ; b])}]) ->
      let var e = match e.core with
        | Ix i when 1 <= i && i <= k -> Some i
        | _ -> None
      in
      begin match var a, var b with
        | Some i, None -> Option.map (fun t -> (i, t)) (lower k b)
        | None, Some i -> Option.map (fun t -> (i, t)) (lower k a)
        | _ -> None
      end
  | _ -> None

(* R-EEI-eq: goal `\EE x : F`; a proved fact
   `ASSUME NEW VARIABLE x, [](x = t), side hypotheses PROVE F`,
   t a state function that does not mention x.
   (tau := sigma with x := t at every state.) *)
let rule_eei_eq (v : view) : string =
  let (ants, g0) = split_goal v.goal in
  let (xs, body) = expect_tquant v Exists g0 in
  let k = List.length xs in
  (* a body `P => Q` is matched as the conclusion Q under the hypotheses P *)
  let (fa, fc) = split_goal body in
  let av = available v ants in
  let (sfs, notes) = sequent_facts v in
  if sfs = [] then
    refuse "there is no usable proved fact of the form@ ASSUME NEW VARIABLE x \
            PROVE A /\\ [](x = t) => F@ (or ASSUME NEW VARIABLE x, [](x = t) \
            PROVE F)@\n%s" (join_reasons notes);
  let try_s (sf : seqfact) : (string, string) result =
    let envs = env_xs v sf.xs in
    let fail fmt =
      Format.kasprintf (fun s ->
        Error (Format.asprintf "with the fact@ @[%s@]:@ %s" (show_fact v sf.sfact) s)) fmt
    in
    if List.length sf.xs <> k then
      fail "it declares %d variable(s), the goal binds %d" (List.length sf.xs) k
    else if not (eq sf.concl fc) then
      fail "its conclusion@ @[%s@]@ is not the body@ @[%s@]@ of the goal"
        (show envs sf.concl) (show envs fc)
    else if missing_lead av sf <> None then
      fail "%s" (lead_reason (show v.env0 (Option.get (missing_lead av sf))))
    else begin
      let eqs = ref [] in
      let bad = List.filter begin fun h ->
        match boxed_equation k h with
        | Some (i, t) ->
            (* the same hypothesis stated twice counts once *)
            if not (List.exists (fun (j, u) -> j = i && eq t u) !eqs) then
              eqs := (i, t) :: !eqs;
            false
        | None -> not (mem_eq h fa || side_hyp av k h)
      end sf.shyps in
      match bad with
      | h :: _ ->
          fail "its hypothesis@ @[%s@]@ is neither of the form [](x = t), with x \
                a variable declared by the fact and t an expression that does \
                not mention these variables, nor a usable fact (or goal \
                antecedent) that does not mention them, nor an antecedent of \
                the body of the goal" (show envs h)
      | [] ->
          let missing = List.filter (fun i ->
            List.length (List.filter (fun (j, _) -> j = i) !eqs) <> 1)
            (List.init k (fun i -> i + 1)) in
          begin match missing with
            | i :: _ ->
                fail "there must be exactly one hypothesis [](%s = t) for the \
                      variable %s" (List.nth sf.xs (k - i)).core (List.nth sf.xs (k - i)).core
            | [] ->
                begin
                  try
                    List.iter begin fun (i, t) ->
                      level_at_most v.env0
                        (Printf.sprintf "the witness for %s," (List.nth sf.xs (k - i)).core)
                        1 t
                    end !eqs;
                    Ok (Format.asprintf "state function witness from the fact %s"
                          (show_fact v sf.sfact))
                  with Refuse msg -> fail "%s" msg
                end
          end
    end
  in
  let results = List.map try_s sfs in
  match first_some (function Ok s -> Some s | Error _ -> None) results with
  | Some how ->
      check_wf v "the goal" g0;
      (* The goal antecedents and the assumptions of the context are used
         for the behavior in which x has the value of t: they do not
         mention x, and being well formed makes them independent of it. *)
      List.iter (check_wf v "the goal antecedent") ants;
      wf_ctx v;
      how
  | None ->
      refuse "%s" (join_reasons
        (List.filter_map (function Error s -> Some s | Ok _ -> None) results @ notes))

let rule_eeintro (v : view) : string =
  match (try Ok (rule_eei_var v) with Refuse msg -> Error msg) with
  | Ok how -> how
  | Error why_var ->
      begin match (try Ok (rule_eei_eq v) with Refuse msg -> Error msg) with
        | Ok how -> how
        | Error why_eq ->
            refuse "neither form of the rule applies.@\n\
                    Variable witness (facts F(v) for a declared variable v):@\n%s@\n\
                    State function witness (fact ASSUME NEW VARIABLE x PROVE \
                    [](x = t) => F(x)):@\n%s" why_var why_eq
      end

(* R-EEE: goal G; an available fact `\EE x : F` (or `B => \EE x : F` with B
   available); a proved fact `ASSUME NEW VARIABLE x, F, side hyps PROVE G`.
   The assumptions of the context, the goal and its antecedents must be
   invariant under stuttering: the proof is transported to a behavior that
   differs from the current one by stuttering steps and by x. *)
let rule_eee (v : view) : string =
  let (ants, g0) = split_goal v.goal in
  let av = available v ants in
  (* an available fact \EE x : F, or B1 => (... => \EE x : F) all of whose
     antecedents are available *)
  let es = List.filter_map begin fun a ->
    match split_goal a with
    | (bs, ({core = Tquant (Exists, xs, body)} as q))
          when List.for_all (has_avail av) bs ->
        Some (q, xs, body)
    | _ -> None
  end av in
  if es = [] then
    refuse "there is no usable fact (or goal antecedent) of the form \\EE x : F,@ \
            or B => \\EE x : F with B usable";
  let (sfs, notes) = sequent_facts v in
  if sfs = [] then
    refuse "there is no usable proved fact of the form@ ASSUME NEW VARIABLE x, F \
            PROVE G@ (or ASSUME NEW VARIABLE x PROVE F => G)@\n%s" (join_reasons notes);
  let try_pair (e, xs, body) (sf : seqfact) : (string, string) result =
    let k = List.length xs in
    let envs = env_xs v sf.xs in
    let fail fmt =
      Format.kasprintf (fun s ->
        Error (Format.asprintf "with@ @[%s@]@ and the fact@ @[%s@]:@ %s"
                 (show v.env0 e) (show_fact v sf.sfact) s)) fmt
    in
    if List.length sf.xs <> k then
      fail "the fact declares %d variable(s), the quantifier binds %d" (List.length sf.xs) k
    else match lower k sf.concl with
      | None ->
          fail "the conclusion@ @[%s@]@ of the fact mentions its variables" (show envs sf.concl)
      | Some c when not (eq c g0) ->
          fail "the conclusion@ @[%s@]@ of the fact is not the goal@ @[%s@]"
            (show v.env0 c) (show v.env0 g0)
      | Some _ when missing_lead av sf <> None ->
          fail "%s" (lead_reason (show v.env0 (Option.get (missing_lead av sf))))
      | Some _ ->
          let fs = conj body in
          let bad = List.filter (fun h -> not (mem_eq h fs || side_hyp av k h)) sf.shyps in
          begin match bad with
            | h :: _ ->
                fail "the hypothesis@ @[%s@]@ of the fact is neither a conjunct of \
                      the body of the quantified formula nor a usable fact (or \
                      goal antecedent) that does not mention the variables of \
                      the fact" (show envs h)
            | [] ->
                begin
                  try
                    check_wf v "the fact" e;
                    Ok (Format.asprintf "eliminates %s with the fact %s"
                          (show v.env0 e) (show_fact v sf.sfact))
                  with Refuse msg -> fail "%s" msg
                end
          end
  in
  let results = List.concat (List.map (fun e -> List.map (try_pair e) sfs) es) in
  match first_some (function Ok s -> Some s | Error _ -> None) results with
  | Some how ->
      check_si v "the goal" g0;
      check_wf v "the goal" g0;
      List.iter begin fun a ->
        check_si v "the goal antecedent" a;
        check_wf v "the goal antecedent" a
      end ants;
      clean_ctx v;
      how
  | None ->
      refuse "%s" (join_reasons
        (List.filter_map (function Error s -> Some s | Ok _ -> None) results @ notes))

(* R-AAI: goal `\AA x : F`; a proved fact
   `ASSUME NEW VARIABLE x, side hyps PROVE F`.  Same conditions on the
   context as R-EEE. *)
let rule_aai (v : view) : string =
  let (ants, g0) = split_goal v.goal in
  let (xs, body) = expect_tquant v Forall g0 in
  let k = List.length xs in
  (* a body `P => Q` is matched as the conclusion Q under the hypotheses P *)
  let (fa, fc) = split_goal body in
  let av = available v ants in
  let (sfs, notes) = sequent_facts v in
  if sfs = [] then
    refuse "there is no usable proved fact of the form@ ASSUME NEW VARIABLE x \
            PROVE F@\n%s" (join_reasons notes);
  let try_s (sf : seqfact) : (string, string) result =
    let envs = env_xs v sf.xs in
    let fail fmt =
      Format.kasprintf (fun s ->
        Error (Format.asprintf "with the fact@ @[%s@]:@ %s" (show_fact v sf.sfact) s)) fmt
    in
    if List.length sf.xs <> k then
      fail "it declares %d variable(s), the goal binds %d" (List.length sf.xs) k
    else if not (eq sf.concl fc) then
      fail "its conclusion@ @[%s@]@ is not the body@ @[%s@]@ of the goal"
        (show envs sf.concl) (show envs fc)
    else if missing_lead av sf <> None then
      fail "%s" (lead_reason (show v.env0 (Option.get (missing_lead av sf))))
    else match List.filter (fun h -> not (mem_eq h fa || side_hyp av k h)) sf.shyps with
      | h :: _ ->
          fail "its hypothesis@ @[%s@]@ is neither an antecedent of the body of \
                the goal nor a usable fact (or goal antecedent) that does not \
                mention the variables of the fact" (show envs h)
      | [] ->
          Ok (Format.asprintf "generalises the fact %s" (show_fact v sf.sfact))
  in
  let results = List.map try_s sfs in
  match first_some (function Ok s -> Some s | Error _ -> None) results with
  | Some how ->
      check_wf v "the goal" g0;
      List.iter begin fun a ->
        check_si v "the goal antecedent" a;
        check_wf v "the goal antecedent" a
      end ants;
      clean_ctx v;
      how
  | None ->
      refuse "%s" (join_reasons
        (List.filter_map (function Error s -> Some s | Ok _ -> None) results @ notes))

(* R-AAE: goal G; an available fact `\AA x : F` (or `B => \AA x : F` with B
   available) with G equal to F[v/x], v as in R-EEI-var.

   The fact `B => \AA x : F`.  Let s be the current behavior, and (ants, g0)
   the reading of the goal that is used: the goal is true of s if g0 is,
   whenever all of ants are (`splittings`).  So assume ants of s.  Every
   available fact is then true of s: it is a conjunct of a usable fact of
   the obligation, or one of ants.  The fact is read with `split_goal` as
   B1, ..., Bn => Q, with Q the formula `\AA x : F`: it is true of s iff Q is
   whenever B1, ..., Bn are.  Each Bi is required to be TRUE or equal to an
   available fact, hence true of s.  So `\AA x : F` is true of s, and from
   there on the rule is the one for an available fact `\AA x : F`.
   Nothing is asked of the context or of the antecedents (no invariance
   under stuttering): all of this is about the one behavior s, as for the
   first form of EEIntro, and unlike EEElim and AAIntro, which carry the
   available facts to another behavior.

   Only an implication is read in this way, and only from the left: the
   antecedents of the fact are never assumed, an `\AA` that is an
   antecedent of the fact is not a candidate (`split_goal` returns it among
   B1, ..., Bn), and the conclusion of one usable implication does not make
   the antecedent of another one available (no closure under modus ponens,
   unlike the first form of EEIntro).  The variables of the instance are
   chosen outside `\AA x : F`; they may occur in B. *)
let rule_aae (v : view) : string =
  let attempt (ants, g0) : (string, string) result =
    let av = available v ants in
    let qs = List.filter_map begin fun a ->
      match split_goal a with
      | (bs, ({core = Tquant (Forall, xs, body)} as q))
            when List.for_all (has_avail av) bs ->
          Some (q, xs, body)
      | _ -> None
    end av in
    if qs = [] then
      Error "there is no usable fact of the form \\AA x : F, \
             or B => \\AA x : F with B usable"
    else begin
      let try_q (a, xs, body) =
        try
          (* an instance equal to the goal mentions the same variables;
             if both are conjunctions, their conjuncts are equal one by one *)
          let pieces = match body.core, g0.core with
            | List (And, cs), List (And, gs) when List.length cs = List.length gs ->
                List.map2 (fun c g -> (c, fun inst -> eq inst g)) cs gs
            | _ -> []
          in
          match find_witness v a xs body ~targets:[g0] ~pieces
                  (fun inst -> eq inst g0) with
          | Some ps ->
              param_free (env_xs v xs) body;
              check_wf v "the fact" a;
              Ok (Format.asprintf "instance %s of %s" (show_witness v xs ps) (show v.env0 a))
          | None ->
              Error (Format.asprintf
                "the goal@ @[%s@]@ is not an instance of the body of@ @[%s@]@ for \
                 declared variables that are pairwise distinct and do not occur \
                 in that formula (even through definitions)"
                (show v.env0 g0) (show v.env0 a))
        with Refuse msg ->
          Error (Format.asprintf "with@ @[%s@]:@ %s" (show v.env0 a) msg)
      in
      let results = List.map try_q qs in
      match first_some (function Ok s -> Some s | Error _ -> None) results with
      | Some how -> Ok how
      | None ->
          Error (join_reasons
            (List.filter_map (function Error s -> Some s | Ok _ -> None) results))
    end
  in
  (* The instance may itself be an implication or a negation: every
     reading of the goal is tried, the complete splitting first.  If the
     conclusion of one reading is an instance, the goal holds. *)
  let results = List.rev_map attempt (splittings v.goal) in
  match first_some (function Ok how -> Some how | Error _ -> None) results with
  | Some how -> how
  | None ->
      begin match results with
        | Error why :: _ -> refuse "%s" why
        | _ -> refuse "internal error: no reading of the goal"
      end

(* [is_var i e]: [e] is the bound variable with index [i] *)
let is_var (i : int) (e : expr) : bool =
  match e.core with
  | Ix m -> m = i
  | _ -> false

let is_prime_of (p : expr -> bool) (e : expr) : bool =
  match e.core with
  | Apply ({core = Internal B.Prime}, [a]) -> p a
  | _ -> false

(* [e] is `a op b` or `b op a` with [pa a] and [pb b]: returns (a, b) *)
let binary (op : B.builtin) (e : expr) (pa : expr -> bool) (pb : expr -> bool)
    : (expr * expr) option =
  match e.core with
  | Apply ({core = Internal o}, [a ; b]) when o = op ->
      if pa a && pb b then Some (a, b)
      else if (op = B.Eq || op = B.Neq) && pa b && pb a then Some (b, a)
      else None
  | _ -> None

(* The subscript `<<h, v>>` of the rules for auxiliary variables, where the
   bound variable (index 1) is one component of a tuple: the candidates for
   the state function [v] (in the context of the obligation).  `<<h, a, b>>`
   is read as `<<h, <<a, b>>>>`, which has the same UNCHANGED. *)
let subscript_candidates (sub : expr) : expr list option =
  match sub.core with
  | Tuple es ->
      let (hs, vs) = List.partition (is_var 1) es in
      if List.length hs <> 1 then None
      else begin
        let vs = List.map (lower 1) vs in
        if List.mem None vs then None
        else begin
          match List.map Option.get vs with
          | [] -> None
          | [v0] -> Some [v0 ; Tuple [v0] @@ sub]
          | vs -> Some [Tuple vs @@ sub]
        end
      end
  | _ -> None

(* [a] is `v' # v` or `v # v'` for one of the candidates [vs] (given in the
   context without the bound variable; [a] is in its scope) *)
let changes (vs : expr list) (a : expr) : expr option =
  match a.core with
  | Apply ({core = Internal B.Neq}, [l ; r]) ->
      let test primed plain =
        match primed.core with
        | Apply ({core = Internal B.Prime}, [w]) when eq w plain ->
            first_some (fun v0 -> if eq (lift 1 v0) plain then Some v0 else None) vs
        | _ -> None
      in
      begin match test l r with
        | Some v0 -> Some v0
        | None -> test r l
      end
  | _ -> None

(* [a] says that one of the candidates [vs] changes, in one of the forms
   v' # v, ~(v' = v) (the definition of #), ~UNCHANGED v (UNCHANGED v is
   v' = v); either orientation of the equation.  Nothing else: UNCHANGED v
   or ~(v' # v), for instance, say the contrary. *)
let changes_any (vs : expr list) (a : expr) : expr option =
  match changes vs a with
  | Some v0 -> Some v0
  | None ->
      begin match a.core with
        | Apply ({core = Internal B.Neg},
                 [{core = Apply ({core = Internal B.Eq}, [l ; r])} as b]) ->
            changes vs (Apply (Internal B.Neq @@ b, [l ; r]) @@ b)
        | Apply ({core = Internal B.Neg},
                 [{core = Apply ({core = Internal B.UNCHANGED}, [w])}]) ->
            first_some (fun v0 -> if eq (lift 1 v0) w then Some v0 else None) vs
        | _ -> None
      end

let expect_single (v : view) (g0 : expr) (what : string) : Util.hint * expr =
  match g0.core with
  | Tquant (Exists, [h], body) -> (h, body)
  | _ ->
      refuse "the goal@ @[%s@]@ is not of the form \\EE %s : ..." (show v.env0 g0) what

(* R-HIST: goal
     \EE h : (h = f) /\ [][h' = g]_<<h, v>>
   or
     \EE h : (h = f) /\ [][C /\ h' = g]_<<h, v>>
   where C says that v changes (v' # v, ~(v' = v) or ~UNCHANGED v);
   f, v state functions without h; g an action in which h occurs only at
   positions where it denotes its current value (`safepos`).

   Why the formula holds for every behavior s0, s1, ...: define the
   values of h by recursion on the steps.  h0 is the value of f in s0.
   In the first form, h(n+1) is the value of g for the step from
   (sn, h = hn) to s(n+1); it is well defined because g does not depend
   on the new value of h (`safepos`, and g is an action: it looks at no
   later state).  Every step then satisfies h' = g, hence [h' = g]_w for
   any subscript w.  In the second form, h(n+1) is that value if v
   changes in the step and hn otherwise: a step that changes v satisfies
   C /\ h' = g, another one leaves <<h, v>> unchanged.  Whether v changes
   is determined by the behavior, since v does not mention h.
   The recursion needs nothing else; any other conjunct in the action
   (a condition on the other variables, a second update, UNCHANGED v)
   could make the formula false and is refused. *)
let rule_history (v : view) : string =
  let (_, g0) = split_goal v.goal in
  let (h, body) = expect_single v g0 "h" in
  let envh = push v.env0 [flex_hyp h] in
  let shape () =
    refuse "the goal@ @[%s@]@ is not of the form@ \\EE h : (h = f) /\\ [][v' # v /\\ \
            h' = g]_<<h, v>>@ (or [][h' = g]_<<h, v>>)" (show v.env0 g0)
  in
  let (init, next) = match conj body with
    | [a ; b] ->
        begin match a.core, b.core with
          | _, Tsub (Box, _, _) -> (a, b)
          | Tsub (Box, _, _), _ -> (b, a)
          | _ -> shape ()
        end
    | _ -> shape ()
  in
  let f = match binary B.Eq init (is_var 1) (fun _ -> true) with
    | Some (_, f) ->
        begin match lower 1 f with
          | Some f -> f
          | None ->
              refuse "the initial value@ @[%s@]@ mentions the variable %s"
                (show envh f) h.core
        end
    | None -> shape ()
  in
  let (act, sub) = match next.core with
    | Tsub (Box, act, sub) -> (act, sub)
    | _ -> shape ()
  in
  let vs = match subscript_candidates sub with
    | Some vs -> vs
    | None ->
        refuse "the subscript@ @[%s@]@ is not a tuple <<%s, v>> with v not \
                mentioning %s" (show envh sub) h.core h.core
  in
  let upd c = binary B.Eq c (is_prime_of (is_var 1)) (fun _ -> true) in
  let bad_action () =
    refuse "the action@ @[%s@]@ is neither %s' = g nor C /\\ %s' = g, where C \
            is v' # v, ~(v' = v) or ~UNCHANGED v for the rest v of the \
            subscript <<%s, v>>;@ no other conjunct is accepted"
      (show envh act) h.core h.core h.core
  in
  (* exactly: the update alone, or the update and "v changes" *)
  let (v0, g) = match conj act with
    | [a] ->
        begin match upd a with
          | Some (_, g) -> (List.hd vs, g)
          | None -> bad_action ()
        end
    | [a ; b] ->
        begin match changes_any vs a, upd b, changes_any vs b, upd a with
          | Some v0, Some (_, g), _, _ -> (v0, g)
          | _, _, Some v0, Some (_, g) -> (v0, g)
          | _ -> bad_action ()
        end
    | _ -> bad_action ()
  in
  level_at_most v.env0 "the initial value" 1 f;
  level_at_most v.env0 "the subscript" 1 v0;
  level_at_most envh "the new value" 2 g;
  if not (safepos envh 1 g) then
    refuse "in the new value@ @[%s@]@ the variable %s occurs under a prime, \
            UNCHANGED, ENABLED, \\cdot, [A]_v or as an argument of an operator \
            that is not a constant operator; it may occur only where it denotes \
            its value in the current state" (show envh g) h.core;
  check_wf v "the goal" g0;
  Format.asprintf "history variable %s" h.core

(* The parts of the formulas of R-CLOCK and R-PACE, for the bound variable
   t (index 1):  t = FALSE,  t' = ~t,  []<><<t' = ~t>>_t  *)
let is_clock_init (c : expr) : bool =
  let is_false e = match e.core with Internal B.FALSE -> true | _ -> false in
  binary B.Eq c (is_var 1) is_false <> None

let is_tick (a : expr) : bool =
  let is_neg_var e = match e.core with
    | Apply ({core = Internal B.Neg}, [a]) -> is_var 1 a
    | _ -> false
  in
  binary B.Eq a (is_prime_of (is_var 1)) is_neg_var <> None

let is_clock_fair (c : expr) : bool =
  match c.core with
  | Apply ({core = Internal (B.Box true)}, [{core = Tsub (Dia, a, s)}]) ->
      is_tick a && is_var 1 s
  | _ -> false

(* R-CLOCK: goal
     \EE t : (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t
   (t := "the number of steps so far is odd".) *)
let rule_clock (v : view) : string =
  let (_, g0) = split_goal v.goal in
  let (t, body) = expect_single v g0 "t" in
  let shape () =
    refuse "the goal@ @[%s@]@ is not of the form@ \\EE t : (t = FALSE) /\\ \
            [][t' = ~t]_t /\\ []<><<t' = ~t>>_t" (show v.env0 g0)
  in
  let is_next c = match c.core with
    | Tsub (Box, a, s) -> is_tick a && is_var 1 s
    | _ -> false
  in
  let cs = conj body in
  if List.length cs = 3
     && List.exists is_clock_init cs && List.exists is_next cs
     && List.exists is_clock_fair cs
  then Format.asprintf "clock variable %s" t.core
  else shape ()

(* [a] says that one of the candidates [vs] does not change, in one of the
   forms v' = v, v = v', UNCHANGED v ([vs] are given in the context without
   the bound variable; [a] is in its scope) *)
let unchanged_any (vs : expr list) (a : expr) : expr option =
  let cand w =
    first_some (fun v0 -> if eq (lift 1 v0) w then Some v0 else None) vs in
  match a.core with
  | Apply ({core = Internal B.Eq}, [l ; r]) ->
      let test primed plain =
        match primed.core with
        | Apply ({core = Internal B.Prime}, [w]) when eq w plain -> cand plain
        | _ -> None
      in
      begin match test l r with
        | Some v0 -> Some v0
        | None -> test r l
      end
  | Apply ({core = Internal B.UNCHANGED}, [w]) -> cand w
  | _ -> None

(* R-PACE: goal
     \EE t : (t = FALSE) /\ [][t' = ~t /\ (t \/ v' = v)]_<<t, v>>
                         /\ []<><<t' = ~t>>_t
   v a state function (level at most 1) in which t does not occur.
   No premise: the formula holds of every behavior.

   Why.  `sigma |= \EE t : F` iff some rho that equals sigma up to
   stuttering, with new values for t, satisfies F (see the head of this
   file).  Let sigma = s0, s1, s2, ...  Take rho = s0, s0, s1, s1, s2, s2,
   ...: every state twice, which only adds stuttering steps to sigma.  Let
   t be FALSE in the first copy of each state and TRUE in the second:
   t = FALSE, TRUE, FALSE, TRUE, ...  Then
    - t = FALSE initially;
    - every step satisfies t' = ~t (~FALSE = TRUE, ~TRUE = FALSE), and
      changes t (TRUE # FALSE);
    - a step from the first to the second copy of s_i starts with
      t = FALSE and leaves every variable but t unchanged; v is a state
      function without t, so its value depends on these variables only:
      v' = v holds;
    - a step from the second copy of s_i to the first copy of s_(i+1)
      starts with t = TRUE: the disjunct t holds.
   So every step satisfies the action t' = ~t /\ (t \/ v' = v), hence
   [..]_w for any subscript w, and every step is a <<t' = ~t>>_t step:
   []<><<t' = ~t>>_t holds.  The three conjuncts are invariant under
   stuttering, as the semantics of \EE requires.

   Unlike R-CLOCK (whose formula follows from this one, since [A]_<<t, v>>
   implies [t' = ~t]_t), this rule is not valid for a reading of \EE that
   cannot add steps: it expresses that a stuttering step can be put
   before every step of the behavior.

   What is checked is the exact shape: three conjuncts; the action is
   the tick and the disjunction `t \/ U`, U saying that v does not change
   for the rest v of the subscript, as [subscript_candidates] reads it
   (the same reading as R-HIST); `lower` in [subscript_candidates]
   guarantees that t does not occur in v, and v must have level <= 1.
   Any other conjunct, in the formula or in the action, could constrain
   the given behavior and is refused; so are variants that happen to be
   valid (initial value TRUE, `~t \/ v' = v`, the subscript t alone,
   UNCHANGED of another state function). *)
let rule_pace (v : view) : string =
  let (_, g0) = split_goal v.goal in
  let (t, body) = expect_single v g0 "t" in
  let envt = push v.env0 [flex_hyp t] in
  let shape () =
    refuse "the goal@ @[%s@]@ is not of the form@ \\EE t : (t = FALSE) /\\ \
            [][t' = ~t /\\ (t \\/ v' = v)]_<<t, v>> /\\ []<><<t' = ~t>>_t@ \
            (exactly these three conjuncts)" (show v.env0 g0)
  in
  let is_box c = match c.core with Tsub (Box, _, _) -> true | _ -> false in
  let cs = conj body in
  if List.length cs <> 3 then shape ();
  let (act, sub) =
    match List.filter is_clock_init cs, List.filter is_box cs,
          List.filter is_clock_fair cs with
    | [_], [{core = Tsub (Box, act, sub)}], [_] -> (act, sub)
    | _ -> shape ()
  in
  let vs = match subscript_candidates sub with
    | Some vs -> vs
    | None ->
        refuse "the subscript@ @[%s@]@ is not a tuple <<%s, v>> with v not \
                mentioning %s" (show envt sub) t.core t.core
  in
  let bad_action () =
    refuse "the action@ @[%s@]@ is not %s' = ~%s /\\ (%s \\/ v' = v), where v \
            is the rest of the subscript <<%s, v>> and v' = v may be written \
            UNCHANGED v;@ no other form and no other conjunct is accepted"
      (show envt act) t.core t.core t.core t.core
  in
  (* [d] is `t \/ U` or `U \/ t`, U saying that a candidate does not change *)
  let stutter d = match d.core with
    | List (Or, [p ; q]) ->
        if is_var 1 p then unchanged_any vs q
        else if is_var 1 q then unchanged_any vs p
        else None
    | _ -> None
  in
  let v0 = match conj act with
    | [a ; b] ->
        begin match is_tick a, stutter b, is_tick b, stutter a with
          | true, Some v0, _, _ -> v0
          | _, _, true, Some v0 -> v0
          | _ -> bad_action ()
        end
    | _ -> bad_action ()
  in
  level_at_most v.env0 "the state function v of the subscript," 1 v0;
  check_wf v "the goal" g0;
  Format.asprintf "pacing variable %s" t.core

(* R-PROPH: guarded one-step prophecy.  With the available facts
     Pi # {}     and     [][C => \E i \in Pi : P]_v
   (usable facts or antecedents of the goal), the goal
     \EE p : (p \in Pi) /\ [][v' # v /\ IF C THEN P[p/i] /\ p' \in Pi
                                         ELSE p' = p]_<<p, v>>
   The guard may be omitted on both sides (C is then TRUE):
     [][\E i \in Pi : P]_v   and   [][v' # v /\ P[p/i] /\ p' \in Pi]_<<p, v>>.
   Pi constant; v a state function; C, P actions; p not in Pi, v, C;
   i only at positions where it is evaluated in the current state.
   (p_n := CHOOSE i \in Pi : P at the first step k >= n that changes v and
   satisfies C.) *)
let rule_prophecy (v : view) : string =
  let (ants, g0) = split_goal v.goal in
  let (p, body) = expect_single v g0 "p" in
  let envp = push v.env0 [flex_hyp p] in
  let av = available v ants in
  let shape () =
    refuse "the goal@ @[%s@]@ is not of the form@ \\EE p : (p \\in Pi) /\\ \
            [][v' # v /\\ IF C THEN P(p) /\\ p' \\in Pi ELSE p' = p]_<<p, v>>@ \
            (or, without guard, [][v' # v /\\ P(p) /\\ p' \\in Pi]_<<p, v>>)"
      (show v.env0 g0)
  in
  let (init, next) = match conj body with
    | [a ; b] ->
        begin match a.core, b.core with
          | _, Tsub (Box, _, _) -> (a, b)
          | Tsub (Box, _, _), _ -> (b, a)
          | _ -> shape ()
        end
    | _ -> shape ()
  in
  let pi = match binary B.Mem init (is_var 1) (fun _ -> true) with
    | Some (_, s) ->
        begin match lower 1 s with
          | Some s -> s
          | None -> refuse "the set@ @[%s@]@ mentions the variable %s" (show envp s) p.core
        end
    | None -> shape ()
  in
  let (act, sub) = match next.core with
    | Tsub (Box, act, sub) -> (act, sub)
    | _ -> shape ()
  in
  let vs = match subscript_candidates sub with
    | Some vs -> vs
    | None ->
        refuse "the subscript@ @[%s@]@ is not a tuple <<%s, v>> with v not \
                mentioning %s" (show envp sub) p.core p.core
  in
  let pi1 = lift 1 pi in
  let is_next_mem c =
    binary B.Mem c (is_prime_of (is_var 1)) (fun s -> eq s pi1) <> None in
  (* the action: v' # v, then either the guarded or the unguarded form *)
  let (v0, rest) =
    let cs = conj act in
    match first_some (fun c -> Option.map (fun v0 -> (v0, c)) (changes vs c)) cs with
    | Some (v0, c) -> (v0, List.filter (fun c' -> c' != c) cs)
    | None ->
        refuse "the action@ @[%s@]@ has no conjunct v' # v, with v the rest of \
                the subscript <<%s, v>>" (show envp act) p.core
  in
  (* guard C (in the context of the obligation) and the conjuncts of P[p/i] *)
  let (guard, pconj) = match rest with
    | [{core = If (c, a, b)}] ->
        let c = match lower 1 c with
          | Some c -> c
          | None -> refuse "the guard@ @[%s@]@ mentions the variable %s" (show envp c) p.core
        in
        if binary B.Eq b (is_prime_of (is_var 1)) (is_var 1) = None then
          refuse "the ELSE branch@ @[%s@]@ is not %s' = %s" (show envp b) p.core p.core;
        (Some c, conj a)
    | _ -> (None, rest)
  in
  let (mems, pconj) = List.partition is_next_mem pconj in
  if List.length mems <> 1 then
    refuse "the action must have exactly one conjunct %s' \\in Pi, with the same \
            set Pi as in the initial condition" p.core;
  if pconj = [] then shape ();
  (* the premises *)
  let nonempty = Apply (Internal B.Neq @@ pi, [pi ; SetEnum [] @@ pi]) @@ pi in
  if not (has_avail av nonempty) then
    refuse "the fact@ @[%s@]@ is not among the usable facts and goal antecedents"
      (show v.env0 nonempty);
  (* P[p/i], with p bound in the place of i, is the same term as P *)
  let pbody = mk_junction And pconj act in
  let ex = Quant (Exists, [ (p, Constant, Domain pi) ], pbody) @@ act in
  let prem_act = match guard with
    | None -> ex
    | Some c -> Apply (Internal B.Implies @@ act, [c ; ex]) @@ act
  in
  let premise = Tsub (Box, prem_act, v0) @@ act in
  if not (has_avail av premise) then
    refuse "the fact@ @[%s@]@ is not among the usable facts and goal antecedents"
      (show v.env0 premise);
  level_at_most v.env0 "the set of predictions" 0 pi;
  level_at_most v.env0 "the subscript" 1 v0;
  Option.iter (level_at_most v.env0 "the guard" 2) guard;
  let envi = push v.env0 [rigid_hyp p] in
  level_at_most envi "the predicted action" 2 pbody;
  if not (safepos envi 1 pbody) then
    refuse "in the predicted action@ @[%s@]@ the prediction %s occurs under a \
            prime, UNCHANGED, ENABLED, \\cdot, [A]_v or as an argument of an operator \
            that is not a constant operator" (show envp pbody) p.core;
  check_wf v "the goal" g0;
  Format.asprintf "prophecy variable %s" p.core


(****************************************************************************)
(* Entry points                                                             *)
(****************************************************************************)

type verdict =
  | Accepted of string
  | Refused of string

let rule_function (r : Method.tquant_rule) : view -> string =
  match r with
  | Method.EEIntro -> rule_eeintro
  | Method.EEElim -> rule_eee
  | Method.AAIntro -> rule_aai
  | Method.AAElim -> rule_aae
  | Method.EEHistory -> rule_history
  | Method.EEClock -> rule_clock
  | Method.EEPace -> rule_pace
  | Method.EEProphecy -> rule_prophecy

(* Does the goal or a usable fact of the obligation contain the mark that
   a WITNESS step leaves on its witness (`Unprimable`)?  The mark is not
   printed, and a marked term is another term than the unmarked one. *)
let has_witness_mark (sq : sequent) : bool =
  let found = ref false in
  let visitor = object
    inherit [unit] E_visit.iter as super
    method! expr scx e =
      match e.core with
      | Internal B.Unprimable -> found := true
      | _ -> super#expr scx e
  end in
  begin
    try
      visitor#expr ((), sq.context) sq.active;
      let cx = ref Dq.empty in
      Dq.iter begin fun _ h ->
        begin match h.core with
          | Fact (e, Visible, _) -> visitor#expr ((), !cx) e
          | _ -> ()
        end;
        cx := Dq.snoc !cx h
      end sq.context
    with
    | (Util.Internal_timeout | Stack_overflow | Out_of_memory) as e -> raise e
    | _ -> ()
  end;
  !found

let witness_note =
  "Note: the obligation contains a term introduced by a WITNESS step.  \
   tlapm marks such a term, and the mark is not printed: a formula with \
   the marked term and the same formula without the mark look alike in \
   this message, but they are different formulas for the rules.  The \
   rules accept a marked term only if it is a constant; otherwise state \
   the instance as a step instead of using WITNESS."

(* [check rule sq] decides whether the rule [rule] proves the obligation
   [sq].  The obligation is expected after `Backend.Prep.expand_defs` and
   `Expr.Elab.normalize`, but this is not relied upon.  Never raises. *)
let check (r : Method.tquant_rule) (sq : sequent) : verdict =
  let name = Method.tquant_rule_name r in
  try
    let v = make_view sq in
    let how = (rule_function r) v in
    Accepted (Format.asprintf "@[<hov2>%s: %s@]" name how)
  with
  | Refuse msg ->
      let note = if has_witness_mark sq then "\n" ^ witness_note else "" in
      Refused (Format.asprintf "@[<v0>The rule %s does not apply:@,@[<hov0>%s@]@]%s"
                 name msg note)
  | Too_large ->
      Refused (Printf.sprintf
        "The rule %s does not apply: the formulas of the obligation are too \
         large after expanding all definitions (more than %d nodes).  The \
         rules for temporal quantifiers expand every definition, also the \
         ones that are not cited." name max_unfold_nodes)
  | Stack_overflow ->
      Refused (Printf.sprintf
        "The rule %s does not apply: a formula of the obligation is too \
         deeply nested after expanding all definitions" name)
  | Util.Internal_timeout ->
      (* tlapm's watchdog (a signal) has interrupted the check: the
         obligation is NOT proved.  Nothing in this module catches this
         exception before this point. *)
      Refused (Printf.sprintf
        "The rule %s does not apply: the check did not finish within \
         tlapm's internal time limit; the formulas of the obligation are \
         probably too large after expanding all definitions" name)
  | e ->
      Refused (Printf.sprintf
        "The rule %s does not apply: internal error (%s)" name (Printexc.to_string e))

(* Debugging (`--debug tquant`): the hypotheses of an obligation with their
   provenance and the verdicts of `si` and `wf`.  Proved hidden facts are
   only counted, unless [all]. *)
let dump ?(all = false) (ff : Format.formatter) (sq : sequent) : unit =
  let open Format in
  try
    let top = make_top sq.context in
    let size = Array.length top.hyps in
    let hidden_derived = ref 0 in
    let verdict f x = try f x; "yes" with Refuse msg -> "NO (" ^ msg ^ ")" in
    fprintf ff "@[<v0>";
    Array.iteri begin fun p h ->
      let env = { top = top ; n = p ; loc = [] } in
      match h.core with
      | Flex nm -> fprintf ff "%4d VARIABLE %s@," p nm.core
      | Fresh (nm, _, k, dom) ->
          let k = match k with
            | Constant -> "CONSTANT" | State -> "STATE" | Action -> "ACTION"
            | Temporal -> "TEMPORAL" | Unknown -> "UNKNOWN" in
          let d = match dom with
            | Unbounded -> ""
            | Bounded (d, _) -> " \\in " ^ show env d in
          if all || p >= size - 40 || k <> "CONSTANT" then
            fprintf ff "%4d NEW %s %s%s@," p k nm.core d
      | Defn _ -> ()
      | FreshTuply _ -> fprintf ff "%4d (tuple declaration)@," p
      | Fact (e, vis, tm) ->
          let tagged = is_derived h in
          if tagged && vis = Hidden && not all then incr hidden_derived
          else begin
            let (s, w) =
              match (try Ok (unfold top p 0 e) with Refuse msg -> Error msg) with
              | Ok u -> (verdict (si env) u, verdict (wf env) u)
              | Error msg -> let m = "NO (cannot be unfolded: " ^ msg ^ ")" in (m, m)
            in
            fprintf ff "%4d FACT %s %s %s@,       SI: %s@,       WF: %s@,       @[%s@]@,"
              p
              (if tagged then "derived   " else "ASSUMPTION")
              (match vis with Visible -> "visible" | Hidden -> "hidden ")
              (match tm with Now -> "now   " | Always -> "always" | NotSet -> "notset")
              s w (show env e)
          end
    end top.hyps;
    if !hidden_derived > 0 then
      fprintf ff "     (and %d hidden derived facts)@," !hidden_derived;
    let env = { top = top ; n = size ; loc = [] } in
    let (s, w) =
      match (try Ok (unfold top size 0 sq.active) with Refuse msg -> Error msg) with
      | Ok u -> (verdict (si env) u, verdict (wf env) u)
      | Error msg -> let m = "NO (cannot be unfolded: " ^ msg ^ ")" in (m, m)
    in
    fprintf ff "     GOAL@,       SI: %s@,       WF: %s@,       @[%s@]@]@." s w
      (show env sq.active)
  with e ->
    fprintf ff "@]@.(tquant dump failed: %s)@." (Printexc.to_string e)


(****************************************************************************)
(* Unit tests                                                               *)
(****************************************************************************)

let%test_module "Expr.Tquant" = (module struct
  (* Expressions are built by hand, with de Bruijn indices: [ix 1] is the
     innermost hypothesis or binder. *)
  let ix n = noprops (Ix n)
  let hint s : Util.hint = noprops s
  let app b args = noprops (Apply (noprops (Internal b), args))
  let prime e = app B.Prime [e]
  let box e = app (B.Box true) [e]
  let equal a b = app B.Eq [a ; b]
  let conj_ a b = app B.Conj [a ; b]
  let num n = noprops (Num (string_of_int n, ""))
  let tsub a v = noprops (Tsub (Box, a, v))
  let tquant q xs b = noprops (Tquant (q, List.map hint xs, b))
  let lambda xs b =
    noprops (Lambda (List.map (fun x -> (hint x, Shape_expr)) xs, b))
  let opaque s args = noprops (Apply (noprops (Opaque s), args))

  let variable s = noprops (Flex (hint s))
  let fresh ?(k = Constant) ?(shp = Shape_expr) s =
    noprops (Fresh (hint s, shp, k, Unbounded))
  let define s body =
    noprops (Defn (noprops (Operator (hint s, body)), User, Hidden, Local))
  let fact ?(vis = Visible) e = noprops (Fact (e, vis, Always))
  let sequent hyps goal =
    noprops (Sequent { context = Dq.of_list hyps ; active = goal })

  let env_of hyps =
    { top = make_top (Dq.of_list hyps) ; n = List.length hyps ; loc = [] }
  let unf env e = unfold env.top env.n 0 e
  let level env e = try Some (slevel env e) with Refuse _ -> None
  let holds f = try f (); true with Refuse _ -> false

  (* VARIABLES x, y: x is [ix 2], y is [ix 1] *)
  let xy = env_of [variable "x" ; variable "y"]
  let x = ix 2
  let y = ix 1

  let%test "levels of well-formed expressions" =
    level xy x = Some 1
    && level xy (prime x) = Some 2
    && level xy (box (equal x (num 0))) = Some 3
    && level xy (app B.ENABLED [equal (prime x) (num 0)]) = Some 1
    && level xy (tsub (equal (prime x) x) y) = Some 3
    && level xy (tquant Exists ["h"] (box (equal (ix 1) (ix 3)))) = Some 3

  let%test "ill-levelled expressions have no level" =
    (* [](x' = x), x'', [][ [](x = 0) ]_y, [][x' = x]_(y'),
       ENABLED [](x = 0), \EE h : h' = x, x' = x /\ [](x = 0) *)
    level xy (box (equal (prime x) x)) = None
    && level xy (prime (prime x)) = None
    && level xy (tsub (box (equal x (num 0))) y) = None
    && level xy (tsub (equal (prime x) x) (prime y)) = None
    && level xy (app B.ENABLED [box (equal x (num 0))]) = None
    && level xy (tquant Exists ["h"] (equal (prime (ix 1)) (ix 3))) = None
    && level xy (conj_ (equal (prime x) x) (box (equal x (num 0)))) = None

  let%test "unknown things have no level" =
    level xy (noprops (Opaque "foo")) = None
    && level xy (opaque "Foo" [x]) = None
    && level (env_of [fresh ~k:Unknown "u"]) (ix 1) = None
    && level (env_of [fresh ~k:Action ~shp:(Shape_op 1) "A" ; variable "x"])
         (noprops (Apply (ix 2, [ix 1]))) = None
    && level xy (app B.Actplus [x ; y]) = None

  (* TRUE(x), =(x, 0, y), Op(x, x) for a declared Op(_), x(y), (x = 0)(y) *)
  let%test "ill-formed applications have no level and are not unfolded" =
    let tt = noprops (Internal B.TRUE) in
    let ops = env_of [fresh ~shp:(Shape_op 1) "Op" ; variable "x"] in
    let refused env e = not (holds (fun () -> ignore (unf env e))) in
    level xy (noprops (Apply (tt, [x]))) = None
    && level xy (app B.Eq [x ; num 0 ; y]) = None
    && level xy (app B.Neg [x ; y]) = None
    && level xy (app B.Eq [x ; y]) = Some 1
    && level ops (noprops (Apply (ix 2, [ix 1 ; ix 1]))) = None
    && level ops (noprops (Apply (ix 2, [ix 1]))) = Some 1
    && refused xy (noprops (Apply (tt, [x])))
    && refused xy (app B.Eq [x ; num 0 ; y])
    && refused xy (noprops (Apply (x, [y])))
    && refused xy (noprops (Apply (equal x (num 0), [y])))
    && refused ops (noprops (Apply (ix 2, [ix 1 ; ix 1])))
    && not (refused ops (noprops (Apply (ix 2, [ix 1]))))

  let%test "an ill-formed application is not a safe position" =
    let env = { xy with loc = [variable "h"] } in
    not (safepos env 1 (noprops (Apply (noprops (Internal B.TRUE), [ix 1]))))
    && not (safepos env 1 (app B.Eq [ix 1 ; num 0 ; ix 2]))
    && safepos env 1 (app B.Eq [ix 1 ; num 0])

  let%test "parameters have the level of their kind" =
    level (env_of [fresh "c"]) (ix 1) = Some 0
    && level (env_of [fresh ~k:State "s"]) (ix 1) = Some 1
    && level (env_of [fresh ~k:Action "a"]) (ix 1) = Some 2
    && level (env_of [fresh ~k:Temporal "t"]) (ix 1) = Some 3
    && level (env_of [fresh ~shp:(Shape_op 1) "Op" ; variable "x"])
         (noprops (Apply (ix 2, [prime (ix 1)]))) = Some 2

  (* The only `Opaque` operator with a level is the intermediate form of
     ENABLED, the operator `E_t.enabled_wrapper_name` applied to
     `LAMBDA v : A`.  The names that this form had before (and that a
     module may use for operators of its own) mean nothing. *)
  let%test "the ENABLED wrapper is a state-level expression" =
    let cdot = E_t.cdot_wrapper_name in
    level xy (opaque enabled_wrapper [lambda ["x1"] (equal (ix 1) (ix 2))]) = Some 1
    && level xy (opaque cdot [lambda ["x1"] (equal (ix 1) (ix 2))]) = None
    && level xy (opaque enabled_wrapper
                   [lambda ["x1"] (box (equal (ix 1) (ix 2)))]) = None
    && level xy (opaque "EnabledWrapper" [lambda ["x1"] (equal (ix 1) (ix 2))]) = None
    && level xy (opaque "R!EnabledWrapper" [lambda ["x1"] (equal (ix 1) (ix 2))]) = None

  (* the wrapper of LAMBDA x1 : x1 = x /\ y' # x is the action y' # x *)
  let%test "a prime that is left in the ENABLED wrapper is refused" =
    let body = conj_ (equal (ix 1) (ix 3)) (app B.Neq [prime (ix 2) ; ix 3]) in
    level xy (opaque enabled_wrapper [lambda ["x1"] body]) = None
    && level xy (app B.ENABLED [lambda ["x1"] body]) = None
    && level xy (app B.ENABLED [lambda ["x1"] (app B.ENABLED [body])]) = Some 1
    && not (holds (fun () -> si xy (box (opaque enabled_wrapper [lambda ["x1"] body]))))

  let%test "definitions of any visibility are unfolded" =
    (* VARIABLE x; Nxt(a) == a' (hidden); the expression Nxt(x) *)
    let env = env_of [variable "x" ; define "Nxt" (lambda ["a"] (prime (ix 1)))] in
    let e = unf env (noprops (Apply (ix 1, [ix 2]))) in
    eq e (prime (ix 2)) && level env e = Some 2

  let%test "[]([A]_v) and [][A]_v have one form" =
    let a = equal (prime x) x in
    eq (unf xy (box (noprops (Sub (Box, a, y))))) (unf xy (tsub a y))
    && eq (unf xy (app B.Diamond [noprops (Sub (Dia, a, y))]))
          (noprops (Tsub (Dia, a, y)))
    && level xy (unf xy (box (noprops (Sub (Box, a, y))))) = Some 3

  (* W(P, a) == [](a = a) /\ P;  Always(P) == []P;  Ap(F(_), a) == F(a) *)
  let%test "the result of a beta-reduction is in canonical form" =
    let a = box (equal x (num 0)) and b = box (equal (num 1) y) in
    let w = lambda ["P" ; "a"] (conj_ (box (equal (ix 1) (ix 1))) (ix 2)) in
    let always = lambda ["P"] (box (ix 1)) in
    let act = equal (prime x) x in
    let ap = noprops (Lambda ([hint "F", Shape_op 1 ; hint "a", Shape_expr],
                              noprops (Apply (ix 2, [ix 1])))) in
    eq (unf xy (noprops (Apply (w, [conj_ a b ; x]))))
       (noprops (List (And, [box (equal x x) ; a ; b])))
    && eq (unf xy (noprops (Apply (always, [noprops (Sub (Box, act, y))]))))
          (tsub act y)
    (* Ap(LAMBDA c : c', x) is x'; Ap(TRUE, x) and Ap(x = 0, y) are refused *)
    && eq (unf xy (noprops (Apply (ap, [lambda ["c"] (prime (ix 1)) ; x])))) (prime x)
    && not (holds (fun () ->
         ignore (unf xy (noprops (Apply (ap, [noprops (Internal B.TRUE) ; x]))))))
    && not (holds (fun () ->
         ignore (unf xy (noprops (Apply (ap, [equal x (num 0) ; y]))))))

  let%test "LET is unfolded" =
    (* LET n == x' IN n = 0 *)
    let e = noprops (Let ([noprops (Operator (hint "n", prime x))],
                          equal (ix 1) (num 0))) in
    eq (unf xy e) (equal (prime x) (num 0))

  (* EnabledWrapper(Op(_)) == FALSE, as the module TLAPS had it, alone or
     copied by INSTANCE under a prefix; the same for CdotWrapper; and an
     operator with another name, which is unfolded *)
  let%test "a definition named as the old ENABLED wrapper is never unfolded" =
    let dummy = noprops (Lambda ([hint "Op", Shape_op 1],
                                 noprops (Internal B.FALSE))) in
    let refused name =
      let env = env_of [define name dummy] in
      not (holds (fun () ->
        ignore (unf env (noprops (Apply (ix 1, [lambda ["a"] (ix 1)]))))))
    in
    List.for_all refused
      [ "EnabledWrapper" ; "CdotWrapper" ; "R!EnabledWrapper" ;
        "R!I!EnabledWrapper" ; "T!M!CdotWrapper" ;
        E_t.enabled_wrapper_name ; "R!" ^ E_t.cdot_wrapper_name ]
    && not (refused "Wrapper") && not (refused "R!MyEnabledWrapper")
    && not (refused "EnabledWrapper!Op")

  let%test "reserved names of the ENABLED and \\cdot wrappers" =
    E_t.is_reserved_wrapper_name "EnabledWrapper"
    && E_t.is_reserved_wrapper_name "A!B!CdotWrapper"
    && E_t.is_reserved_wrapper_name E_t.enabled_wrapper_name
    && not (E_t.is_reserved_wrapper_name "EnabledWrapper2")
    && not (E_t.is_reserved_wrapper_name "EnabledWrapper!x")
    && not (E_t.is_reserved_wrapper_name "")
    && E_t.is_action_wrapper_name E_t.cdot_wrapper_name
    && not (E_t.is_action_wrapper_name "EnabledWrapper")
    && not (E_t.is_action_wrapper_name ("R!" ^ E_t.enabled_wrapper_name))

  let%test "conjunctions have one form; = is symmetric; names are ignored" =
    let a = box (equal x (num 0)) and b = box (equal (num 1) y) in
    eq (unf xy (conj_ a (conj_ b a))) (unf xy (noprops (List (And, [a ; b ; a]))))
    && eq (equal x y) (equal y x)
    && not (eq (equal x y) (equal x x))
    && eq (tquant Exists ["h"] (box (equal (ix 1) (ix 3))))
          (tquant Exists ["g"] (box (equal (ix 3) (ix 1))))

  let%test "SI: temporal formulas built from state predicates and [][A]_v" =
    holds (fun () -> si xy (conj_ (box (equal x (num 0))) (tsub (equal (prime x) x) x)))
    && holds (fun () -> si xy (tquant Exists ["h"] (box (equal (ix 1) (ix 3)))))
    && holds (fun () -> si (env_of [fresh ~k:State "s"]) (ix 1))

  let%test "SI: actions, TEMPORAL parameters, sequents declaring variables" =
    not (holds (fun () -> si xy (equal (prime x) x)))
    && not (holds (fun () -> si (env_of [fresh ~k:Temporal "t"]) (ix 1)))
    && not (holds (fun () -> si (env_of [fresh ~k:Action "a"]) (ix 1)))
    && not (holds (fun () ->
         si xy (sequent [variable "z" ; fact (equal (ix 1) (num 0))]
                  (equal (ix 2) (num 0)))))
    && holds (fun () ->
         si xy (sequent [fresh "c" ; fact (equal (ix 1) (num 0))]
                  (equal (ix 2) (num 0))))

  let%test "WF: the body of every temporal quantifier is SI" =
    let bad = tquant Exists ["q"] (app B.Neq [prime (ix 3) ; ix 3]) in
    not (holds (fun () -> wf xy (app B.Neg [bad])))
    && holds (fun () -> wf xy (app B.Neg [tquant Exists ["q"] (box (equal (ix 1) (ix 3)))]))

  let%test "SafePos" =
    (* VARIABLE x; CONSTANT Op(_); ACTION Act(_); the variable h is [ix 1] *)
    let env = { (env_of [variable "x" ; fresh ~shp:(Shape_op 1) "Op" ;
                         fresh ~k:Action ~shp:(Shape_op 1) "Act"])
                with loc = [variable "h"] } in
    let h = ix 1 in
    let apply f args = noprops (Apply (f, args)) in
    safepos env 1 (noprops (Tuple [h ; prime (ix 4)]))
    && safepos env 1 (apply (ix 3) [h])
    && safepos env 1 (noprops (Choose (hint "z", None, equal (ix 1) (ix 2))))
    && safepos env 1 (app B.ENABLED [equal (prime (ix 4)) (num 0)])
    && not (safepos env 1 (prime h))
    && not (safepos env 1 (app B.UNCHANGED [h]))
    && not (safepos env 1 (app B.ENABLED [equal (prime (ix 4)) h]))
    && not (safepos env 1 (apply (ix 2) [h]))
    && not (safepos env 1 (noprops (Sub (Box, noprops (Internal B.FALSE), h))))
    && not (safepos env 1 (noprops (Choose (hint "z", None,
                                            equal (ix 1) (prime (ix 2))))))

  (* VARIABLE x; the fact ASSUME NEW VARIABLE a PROVE [](a = a); the goal
     \AA a : [](a = a) *)
  let aai_obligation mark =
    let s = sequent [variable "a"] (box (equal (ix 1) (ix 1))) in
    { context = Dq.of_list [variable "x" ; mark (fact s)] ;
      active = tquant Forall ["a"] (box (equal (ix 1) (ix 1))) }

  let%test "a proved sequent is accepted by AAIntro, an assumed one is not" =
    (match check Method.AAIntro (aai_obligation mark_derived) with
     | Accepted _ -> true
     | Refused _ -> false)
    && (match check Method.AAIntro (aai_obligation (fun h -> h)) with
        | Accepted _ -> false
        | Refused _ -> true)

  let%test "the property derived is only for facts" =
    is_derived (mark_derived (fact x))
    && not (is_derived (fact x))
    && not (is_derived (mark_derived (variable "x")))

  let%test "an action-level assumption makes AAIntro refuse" =
    let sq = aai_obligation mark_derived in
    let cx = Dq.cons (variable "y")
               (Dq.cons (fact ~vis:Hidden (equal (prime (ix 1)) (ix 1))) sq.context) in
    (* the assumption y' = y is before x and the fact: the indices of the
       rest of the context are not affected *)
    match check Method.AAIntro { sq with context = cx } with
    | Accepted _ -> false
    | Refused _ -> true

  (* The domain of a tuple declaration (PICK <<c, d>> \in S) is an
     assumption that the checker does not inspect: any such declaration
     in the context makes every rule that looks at the assumptions refuse. *)
  let%test "a tuple declaration in the context is refused" =
    let sq = aai_obligation mark_derived in
    let dom = noprops (SetEnum [noprops (Tuple [num 0 ; num 0])]) in
    let tuply = noprops (FreshTuply ([hint "c" ; hint "d"], Bounded (dom, Visible))) in
    let refused r sq = match check r sq with
      | Accepted _ -> false
      | Refused _ -> true
    in
    refused Method.AAIntro { sq with context = Dq.cons tuply sq.context }
    && refused Method.AAElim { sq with context = Dq.cons tuply sq.context }
    && refused Method.EEClock { sq with context = Dq.cons tuply sq.context }
    && refused Method.AAIntro
         { sq with context =
             Dq.cons (noprops (FreshTuply ([hint "c" ; hint "d"], Unbounded)))
               sq.context }

  (* VARIABLES y, z; the assumption A == [](z = 0); the proved fact
       S == ASSUME [](z = 0), NEW VARIABLE h, [](h = z) PROVE [](z = 0)
     whose first hypothesis comes before the declaration of its variable.
     Inside S the hypothesis [](h = z) is in the scope of the leading
     hypothesis and of h: z is [ix 4] there, and [ix 5] in the conclusion. *)
  let lead_obligation ?(vis = Visible) goal =
    let s = sequent [ fact (box (equal (ix 2) (num 0))) ; variable "h" ;
                      fact (box (equal (ix 1) (ix 4))) ]
              (box (equal (ix 5) (num 0))) in
    { context = Dq.of_list [ variable "y" ; variable "z" ;
                             fact ~vis (box (equal (ix 1) (num 0))) ;
                             mark_derived (fact s) ] ;
      active = goal }
  let implies a b = app B.Implies [a ; b]
  let accepted r sq = match check r sq with
    | Accepted _ -> true
    | Refused _ -> false

  let%test "a hypothesis before the variables of the fact must be usable" =
    (* (\EE x : [](x = z)) => [](z = 0), then the same about y, which the
       fact does not say (and which is false for z = 0, y = 1) *)
    let about i = implies (tquant Exists ["x"] (box (equal (ix 1) (ix (i + 1)))))
                    (box (equal (ix i) (num 0))) in
    accepted Method.EEElim (lead_obligation (about 3))
    && not (accepted Method.EEElim (lead_obligation (about 4)))
    && not (accepted Method.EEElim (lead_obligation ~vis:Hidden (about 3)))
    (* the leading hypothesis as an antecedent of the goal *)
    && accepted Method.EEElim
         (lead_obligation ~vis:Hidden
            (implies (conj_ (box (equal (ix 3) (num 0)))
                        (tquant Exists ["x"] (box (equal (ix 1) (ix 4)))))
               (box (equal (ix 3) (num 0)))))

  let%test "a constant declared before the variables of the fact is refused" =
    (* VARIABLE z; S == ASSUME NEW n, NEW VARIABLE h, [](h = h) PROVE [](h = h) *)
    let s = sequent [ fresh "n" ; variable "h" ; fact (box (equal (ix 1) (ix 1))) ]
              (box (equal (ix 2) (ix 2))) in
    let sq = { context = Dq.of_list [ variable "z" ; mark_derived (fact s) ] ;
               active = tquant Forall ["h"]
                          (implies (box (equal (ix 1) (ix 1)))
                             (box (equal (ix 1) (ix 1)))) } in
    not (accepted Method.AAIntro sq)

  let contains (msg : string) (sub : string) : bool =
    let n = String.length msg and k = String.length sub in
    let rec go i = i + k <= n && (String.sub msg i k = sub || go (i + 1)) in
    go 0

  (* VARIABLE x; D0 == <<x, x>>, D1 == <<D0, D0>>, ..., D39; the goal
     \EE t : t = D39 (for EEClock) has about 2^40 nodes after unfolding *)
  let%test "a formula that is too large after unfolding is refused" =
    let pair = noprops (Tuple [ix 1 ; ix 1]) in
    let defs = List.init 40 (fun i -> define (Printf.sprintf "D%d" i) pair) in
    let sq = { context = Dq.of_list (variable "x" :: defs) ;
               active = tquant Exists ["t"] (equal (ix 1) (ix 2)) } in
    let t0 = Sys.time () in
    (match check Method.EEClock sq with
     | Refused msg -> contains msg "too large after expanding all definitions"
     | Accepted _ -> false)
    && Sys.time () -. t0 < 5.

  (* VARIABLE x; the goal \EE h : (h = 0) /\ [][h' = <<...<<h', 0>>..., 0>>]_<<h, x>>
     with 60000 nested tuples: SafePos takes time quadratic in the depth
     (and would refuse at the end, because of the prime).  The check is
     interrupted by the watchdog of tlapm, as in `Backend.Prep`: the
     result must be a refusal. *)
  let%test "a check interrupted by the internal timeout is a refusal" =
    let rec chain k e =
      if k = 0 then e else chain (k - 1) (noprops (Tuple [e ; num 0])) in
    let g = chain 60000 (prime (ix 1)) in
    let body =
      conj_ (equal (ix 1) (num 0))
        (tsub (equal (prime (ix 1)) g) (noprops (Tuple [ix 1 ; ix 2]))) in
    let sq = { context = Dq.of_list [variable "x"] ;
               active = tquant Exists ["h"] body } in
    match Util.run_with_timeout 0.3 (fun () -> check Method.EEHistory sq) () with
    | Some (Accepted _) -> false
    | Some (Refused msg) -> contains msg "internal time limit"
    | None -> true  (* a second alarm, after [check] had answered *)

  (* VARIABLE x; NEW c \in {\EE q : q' # q}; the fact
     ASSUME NEW VARIABLE a, [](a = 0) PROVE [](a = 0); goal \EE a : [](a = 0).
     The domain is not well formed: the second form of EEIntro, which
     moves the assumptions to another behavior, must not accept it. *)
  let%test "the domain of a declared constant must be well formed" =
    let bad = tquant Exists ["q"] (app B.Neq [prime (ix 1) ; ix 1]) in
    let s = sequent [variable "a" ; fact (box (equal (ix 1) (num 0)))]
              (box (equal (ix 2) (num 0))) in
    let goal = tquant Exists ["a"] (box (equal (ix 1) (num 0))) in
    let ob dom =
      { context = Dq.of_list
          [ variable "x" ;
            noprops (Fresh (hint "c", Shape_expr, Constant, dom)) ;
            mark_derived (fact s) ] ;
        active = goal } in
    (match check Method.EEIntro (ob Unbounded) with
     | Accepted _ -> true
     | Refused _ -> false)
    && (match check Method.EEIntro
                (ob (Bounded (noprops (SetEnum [bad]), Visible))) with
        | Accepted _ -> false
        | Refused _ -> true)

  (* R-PACE.  VARIABLES x, y; under \EE t: t is [ix 1], x [ix 3], y [ix 2].
     [pace ~act ~sub ()] is
       \EE t : (t = init) /\ [][act tick]_sub /\ []<><<tick>>_fsub
     with tick the action t' = ~t. *)
  let t = ix 1 and x3 = ix 3 and y2 = ix 2
  let tuple es = noprops (Tuple es)
  let disj a b = app B.Disj [a ; b]
  let pace ?(init = noprops (Internal B.FALSE)) ?(fsub = t) ?(more = [])
      ~act ~sub () =
    let tick = equal (prime t) (app B.Neg [t]) in
    tquant Exists ["t"]
      (noprops (List (And, [ equal t init ;
                             tsub (act tick) sub ;
                             box (noprops (Tsub (Dia, tick, fsub))) ] @ more)))
  let pace_ok ?(cx = [variable "x" ; variable "y"]) g =
    match check Method.EEPace { context = Dq.of_list cx ; active = g } with
    | Accepted _ -> true
    | Refused _ -> false
  let stut v tick = conj_ tick (disj t (equal (prime v) v))

  let%test "EEPace accepts its formula" =
    (* [][t' = ~t /\ (t \/ x' = x)]_<<t, x>> *)
    pace_ok (pace ~act:(stut x3) ~sub:(tuple [t ; x3]) ())
    (* the conjuncts and the disjuncts in the other order, UNCHANGED, the
       subscript <<x, y, t>> for v = <<x, y>> *)
    && pace_ok (pace
         ~act:(fun tick ->
           conj_ (disj (app B.UNCHANGED [tuple [x3 ; y2]]) t) tick)
         ~sub:(tuple [x3 ; y2 ; t]) ())
    (* v is a state-level expression: <<x, ENABLED (y' # x)>> *)
    && (let v = tuple [x3 ; app B.ENABLED [app B.Neq [prime y2 ; x3]]] in
        pace_ok (pace ~act:(stut v) ~sub:(tuple [t ; v]) ()))
    (* under an antecedent, which is ignored *)
    && pace_ok (app B.Implies
         [ box (equal (ix 2) (num 0)) ;
           pace ~act:(stut x3) ~sub:(tuple [t ; x3]) () ])

  let%test "EEPace: v is a state function without the bound variable" =
    let refused v = not (pace_ok (pace ~act:(stut v) ~sub:(tuple [t ; v]) ())) in
    (* v = <<x, t>>;  v = x' (an action);  v = [](x = 0);  an unknown
       identifier;  a parameter of unknown level *)
    refused (tuple [x3 ; t])
    && refused (prime x3)
    && refused (box (equal x3 (num 0)))
    && refused (noprops (Opaque "foo"))
    && not (pace_ok ~cx:[fresh ~k:Unknown "u" ; variable "y"]
              (pace ~act:(stut x3) ~sub:(tuple [t ; x3]) ()))
    (* a STATE parameter is a state function: its instances cannot mention
       the bound variable *)
    && pace_ok ~cx:[fresh ~k:State "u" ; variable "y"]
         (pace ~act:(stut x3) ~sub:(tuple [t ; x3]) ())
    && not (pace_ok ~cx:[fresh ~k:Action "u" ; variable "y"]
              (pace ~act:(stut x3) ~sub:(tuple [t ; x3]) ()))

  let%test "EEPace refuses every other shape" =
    let sub = tuple [t ; x3] in
    let refused g = not (pace_ok g) in
    let tt = noprops (Internal B.TRUE) in
    (* the initial value TRUE (a valid formula, not this rule) *)
    refused (pace ~init:tt ~act:(stut x3) ~sub ())
    (* a fourth conjunct *)
    && refused (pace ~more:[box (equal x3 (num 0))] ~act:(stut x3) ~sub ())
    (* fairness on x *)
    && refused (pace ~fsub:x3 ~act:(stut x3) ~sub ())
    (* the action: without the disjunct t; with t /\ ..; with x' # x; with
       a third conjunct; with t' = t for the tick; ~t \/ x' = x *)
    && refused (pace ~act:(fun tick -> conj_ tick (equal (prime x3) x3)) ~sub ())
    && refused (pace ~act:(fun tick ->
         conj_ tick (conj_ t (equal (prime x3) x3))) ~sub ())
    && refused (pace ~act:(fun tick ->
         conj_ tick (disj t (app B.Neq [prime x3 ; x3]))) ~sub ())
    && refused (pace ~act:(fun tick ->
         conj_ (stut x3 tick) (equal (prime y2) y2)) ~sub ())
    && refused (pace ~act:(fun _ ->
         conj_ (equal (prime t) t) (disj t (equal (prime x3) x3))) ~sub ())
    && refused (pace ~act:(fun tick ->
         conj_ tick (disj (app B.Neg [t]) (equal (prime x3) x3))) ~sub ())
    (* the subscript: t alone; without t; another state function than the
       one that stutters; one more component *)
    && refused (pace ~act:(stut x3) ~sub:t ())
    && refused (pace ~act:(stut x3) ~sub:(tuple [x3 ; y2]) ())
    && refused (pace ~act:(stut y2) ~sub ())
    && refused (pace ~act:(stut x3) ~sub:(tuple [t ; x3 ; y2]) ())
    (* two bound variables *)
    && refused (tquant Exists ["s" ; "t"]
         (noprops (List (And, [ equal t (noprops (Internal B.FALSE)) ])))) 

  (* R-EEI-var with usable implications: VARIABLES x, v; the goal
     A => \EE h : [](h = x) with the fact A => [](v = x) *)
  let%test "EEIntro uses a usable implication whose antecedents are available" =
    (* all formulas are written in the context x, v; the k-th fact and the
       goal are then shifted over the facts before them *)
    let x = ix 2 and v = ix 1 in
    let a = box (equal v (num 0)) and b = box (equal x (num 0)) in
    let inst = box (equal v x) in
    let goal = tquant Exists ["h"] (box (equal (ix 1) (ix 3))) in
    let imp p q = app B.Implies [p ; q] in
    let at k e = if k = 0 then e else Subst.app_expr (Subst.shift k) e in
    let ok ?(goal_ants = []) facts =
      let cx = [variable "x" ; variable "v"]
               @ List.mapi (fun k e -> fact (at k e)) facts in
      let g = at (List.length facts) (List.fold_right imp goal_ants goal) in
      match check Method.EEIntro { context = Dq.of_list cx ; active = g } with
      | Accepted _ -> true
      | Refused _ -> false
    in
    ok [inst]
    && ok ~goal_ants:[a] [imp a inst]
    && ok ~goal_ants:[conj_ a b] [imp b (imp a inst)]
    && ok [a ; imp a inst]
    && ok ~goal_ants:[a] [imp a b ; imp b inst]
    (* an antecedent is missing; the implication is circular; the
       antecedent is itself an implication *)
    && not (ok [imp a inst])
    && not (ok ~goal_ants:[a] [imp (conj_ a b) inst])
    && not (ok [imp inst inst])
    && not (ok [a ; imp (imp a inst) inst])

  (* R-AAE with usable implications: VARIABLES x, v; the goal [](v = x),
     an instance of \AA h : [](h = x) *)
  let%test "AAElim uses a usable implication whose antecedents are available" =
    let x = ix 2 and v = ix 1 in
    let a = box (equal v (num 0)) and b = box (equal x (num 0)) in
    let inst = box (equal v x) in
    let all = tquant Forall ["h"] (box (equal (ix 1) (ix 3))) in
    let imp p q = app B.Implies [p ; q] in
    let neg p = app B.Neg [p] in
    let at k e = if k = 0 then e else Subst.app_expr (Subst.shift k) e in
    let ok ?(goal_ants = []) facts =
      let cx = [variable "x" ; variable "v"]
               @ List.mapi (fun k e -> fact (at k e)) facts in
      let g = at (List.length facts) (List.fold_right imp goal_ants inst) in
      match check Method.AAElim { context = Dq.of_list cx ; active = g } with
      | Accepted _ -> true
      | Refused _ -> false
    in
    ok [all]
    (* the antecedent of the fact is an antecedent of the goal, a usable
       fact, two antecedents, the implication is a goal antecedent; the
       variable of the instance occurs in the antecedent a *)
    && ok ~goal_ants:[a] [imp a all]
    && ok [a ; imp a all]
    && ok ~goal_ants:[conj_ a b] [imp b (imp a all)]
    && ok ~goal_ants:[b] [a ; imp (conj_ a b) all]
    && ok ~goal_ants:[imp a all ; a] []
    (* an antecedent is missing; one of two is missing; the antecedent is
       only the conclusion of another implication; \AA is the antecedent;
       the implication is an antecedent; \AA is negated *)
    && not (ok [imp a all])
    && not (ok ~goal_ants:[a] [imp (conj_ a b) all])
    && not (ok ~goal_ants:[a] [imp b (imp a all)])
    && not (ok ~goal_ants:[a] [imp a b ; imp b all])
    && not (ok [imp all a])
    && not (ok [a ; imp (imp a all) a])
    && not (ok [a ; imp a (neg all)])
    && not (ok [neg (imp a all)])
end)
