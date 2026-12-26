(*
 * frontend/pltl.ml
 *
 * The PLTL frontend expands definitions of [A]_v, <<A>>_v, \leadsto, WF and SF
 * (consider a version that does not expand the fairness predicates) and
 * coalesce all applications except those allowed in PLTL.

 * Copyright (C) 2013-2019  INRIA and Microsoft Corporation
 *)

open Ext
open Property

open Expr.T
open Proof.T
open Expr.Subst

module B = Builtin

(* Whether replacing the subformula at hand by a weaker formula weakens
(`Pos`) or strengthens (`Neg`) the obligation, or is not known to do
either (`Mixed`). *)
type polarity = Pos | Neg | Mixed

let opposite = function
  | Pos -> Neg
  | Neg -> Pos
  | Mixed -> Mixed

type scope = {
  polarity : polarity ;
  (* The declarations in scope, innermost first, as their name in the
     source and their position in the context, counted from the front. *)
  decls : (string * int) list ;
  (* In a sequent that occurs in the obligation: the sequent with its
     context, the declarations in scope outside of it, and those that
     instantiate a declaration of the sequent. *)
  nested : (ctx * expr * (string * int) list * int list ref) option ;
}

(* The LS4 back-end prints a sequent as the implication from its
   assumptions to its goal: it has no quantifiers for the declarations of
   the sequent. For the sequent of the obligation this is correct, the
   obligation being proved for arbitrary values of what it declares. For a
   sequent `ASSUME NEW c, P(c) PROVE Q(c)` that occurs in the obligation,
   the implication `P(c) => Q(c)` is only an instance of the sequent.

   - Where the sequent is a fact that can be used (negative polarity), an
     instance is a weaker fact, which is sound. The instance is chosen here,
     by naming the declaration: a declaration of the sequent is given the
     name of the declaration of the same name and kind that is in scope, if
     any, which makes it the same symbol for LS4. This keeps `BY Lemma, PTL`
     working where the lemma and the current context declare the same names.
     Otherwise the declaration gets a name of its own, which amounts to
     the instance for a fresh symbol.

     A constant may be instantiated by any constant. For other declarations
     (variables; state, action and temporal operators) the instance must be a
     renaming that does not identify two of them: the meaning of `ENABLED`
     under a substitution of variables is not the substitution instance.
     So the target must not occur in the sequent, also not through a
     definition or a declared operator that may depend on it, and not be
     used twice. An operator that the sequent declares before a variable
     does not depend on that variable. So the target of the variable must
     be declared after the target of the operator, which then does not
     depend on it.

   - Elsewhere, for example where the sequent is an assumption of a fact,
     the instance is not implied by the sequent. The sequent is coalesced as
     a whole (see `Coalesce.coalesce`).
*)
let coalesce_fol =
  let rigid h = match h.core with
    | Fresh (_, _, Constant, _) -> true
    | _ -> false
  in
  let same_kind h g = match h.core, g.core with
    | Fresh (_, shp, kind, _), Fresh (_, shp', kind', _) ->
        shp = shp' && kind = kind'
    | Flex _, Flex _ -> true
    | _ -> false
  in
  let flex h = match h.core with
    | Flex _ -> true
    | _ -> false
  in
  let visitor names = object (self : 'self)
    inherit [scope] Expr.Visit.map as super
    method expr ((s, cx) as scx) e = begin match e.core with
      (* pltl expr are not changed *)
      | Apply ({ core = Internal B.Neg } as op, [f]) ->
          Apply (op, [self#expr ({ s with polarity = opposite s.polarity }, cx) f]) @@ e
      | Apply ({ core = Internal B.Implies } as op, [f ; g]) ->
          let f = self#expr ({ s with polarity = opposite s.polarity }, cx) f in
          Apply (op, [f ; self#expr scx g]) @@ e
      | Apply ({ core = Internal B.Equiv }, _) ->
          super#expr ({ s with polarity = Mixed }, cx) e
      | Apply ({ core = (
          Internal B.Conj
        | Internal B.Disj
        | Internal B.TRUE
        | Internal B.FALSE
        | Internal B.Box _
        | Internal B.Diamond
        | Internal B.Prime
      )}, _) -> super#expr scx e
      | Sequent sq ->
          let hyps p = Deque.fold_left (fun b h -> b && p h) true sq.context in
          let visible_fact h = match h.core with
            | Fact (_, Visible, _) -> true
            | _ -> false
          in
          (* a hidden assumption is not printed: the implication would be
             stronger than the sequent *)
          let not_hidden_fact h = match h.core with
            | Fact (_, Hidden, _) -> false
            | _ -> true
          in
          if hyps visible_fact
             || (s.polarity = Neg && hyps not_hidden_fact)
          then begin
            let s = { s with nested = Some (cx, e, s.decls, ref []) } in
            let (_, sq) = self#sequent (s, cx) sq in
            Sequent sq @@ e
          end else
            Coalesce.coalesce cx e
      | List _ -> super#expr scx e
      |  Internal (
        B.Conj
        | B.Disj
        | B.Implies
        | B.Equiv
        | B.TRUE
        | B.FALSE
        | B.Box _
        | B.Diamond
        | B.Prime
        | B.Neg
      ) -> e
      | _ -> Coalesce.coalesce cx e
      end
    method sequent (s, cx) sq =
      let ((s', cx), hyps) =
        self#hyps ({ s with polarity = opposite s.polarity }, cx) sq.context in
      let scx = ({ s' with polarity = s.polarity }, cx) in
      (scx, { context = hyps ; active = self#expr scx sq.active })
    method hyp ((s, cx) as scx) h = match h.core with
      | Fact (e, vis, tm) ->
          let h = Fact (self#expr scx e, vis, tm) @@ h in
          (Expr.Visit.adj scx h, h)
      | _ ->
          (* The names of declarations identify them in the names of
             coalesced expressions. The bodies of definitions are not
             printed. *)
          let name = hyp_name h in
          let target = match s.nested with
            | Some (seq_cx, seq, outer, used) ->
                let usable (_, pos) =
                  let g = Option.get (Deque.nth cx pos) in
                  let before p =
                    let g = Option.get (Deque.nth cx p) in
                    p < pos || rigid g || flex g
                  in
                  same_kind h g
                  && (rigid h
                      || (not (List.mem pos !used)
                          && (not (flex h) || List.for_all before !used)
                          && not (Coalesce.may_refer_to seq_cx seq pos)))
                in
                begin match List.find_opt (fun (nm, _) -> nm = name) outer with
                | Some ((_, pos) as decl) when usable decl ->
                    used := pos :: !used ;
                    Some (hyp_name (Option.get (Deque.nth cx pos)))
                | _ -> None
                end
            | None -> None
          in
          let h = match target with
            | Some name -> Coalesce.set_hyp_name h name
            | None -> Coalesce.unique_hyp_name names h
          in
          let s = { s with decls = (name, Deque.size cx) :: s.decls } in
          (Expr.Visit.adj (s, cx) h, h)
  end in
  fun cx e ->
    let s = { polarity = Pos ; decls = [] ; nested = None } in
    match e.core with
    | Sequent sq ->
        let (_, sq) = (visitor (Hashtbl.create 17))#sequent (s, cx) sq in
        Sequent sq @@ e
    | _ -> assert false

let adj = Expr.Visit.adj

let box_assumptions =
  let visitor = object (self : 'self)
    inherit [unit] Expr.Visit.map as super
  method hyp scx h = match h.core with
  | Fact (e, Visible, Always) ->
    let h =
    Fact (Apply (Internal (B.Box true) @@ e, [self#expr scx e]) @@ e,
      Visible, Always) @@ h in
        (adj scx h, h)
  | _ -> super#hyp scx h
  end in
  fun scx e ->
    visitor#expr scx e


let expand_domains =
  let visitor = object (self : 'self)
    inherit [Expr.Subst.sub option] Expr.Visit.map as super
      method hyps (s, cx) hs = match Deque.front hs with
        | None -> ((s,cx), Deque.empty)
        | Some ({core = Fresh (nm, shp, lc, Bounded (r, rvis))} as h, hs) ->
          let s = match s with None -> shift 0 | Some s -> s in
          let h1 = Fresh (nm, shp, lc, Unbounded) @@ h in
          let cx = Deque.snoc cx h1 in
          let sr = app_expr (compose (shift 1) s) r in
          let s = bumpn 1 s in
          let e2 = Apply ((Internal B.Mem) @@ nm, [Ix 1 @@ nm ; sr]) @@ r in
          (* The time of the hypothesis `c \in S`.  It holds always if it
             holds now when it is closed under suffixes as a formula: in
             practice, when `c` and `S` are constant.  Closure under
             suffixes of `S` alone means nothing here: `S` is a set, and
             if `S` is a formula such as `[](x = 0)`, the truth of
             `c \in S` is not that of `S`. *)
          let tm = match lc with
            | Constant -> Expr.Temporal_props.compute_time cx e2
            | _ -> Now in
          let h2 = Fact (e2, rvis, tm) @@ e2 in
          let cx = Deque.snoc cx h2 in
          let s = compose (shift 1) s in
          let (scx, hs) = self#hyps (Some s, cx) hs in
          (scx, Deque.cons h1 (Deque.cons h2 hs))
        | Some (h, hs) ->
          let ((s, cx), h) = self#hyp (s, cx) h in
          let s =
            match s with
            | None -> None
            | Some s -> Some (bump s)
          in
          let (scx, hs) = self#hyps (s, cx) hs in
          (scx, Deque.cons h hs)
      method expr (s, cx) e =
        match s with
        | None -> super#expr (s, cx) e
        | Some s -> super#expr (None, cx) (app_expr s e)
    end in
    fun (_, cx) e ->
      visitor#expr (None, cx) e

let process_eob ob =
  let cx = Deque.empty in
  let scx = ((), cx) in
  let ob = Coalesce.rename_with_kind cx ob in
  let ob = Expr.Tla_norm.expand_fairness scx ob in
  let ob = Expr.Tla_norm.expand_leadsto scx ob in
  let ob = Expr.Tla_norm.expand_action scx ob in
  let ob = expand_domains scx ob in
  let ob = box_assumptions scx ob in
  let ob = Expr.SubstOp.compute_subst cx ob in
  let ob = Expr.Levels.compute_level cx ob in
  let ob = Coalesce.unmark_constants cx ob in
  let ob = coalesce_fol cx ob in
  ob

let process_obligation ob =
  match (process_eob (noprops (Sequent ob.obl.core))).core
  with
  | Sequent sq -> { ob with obl = { ob.obl with core = sq } }
  | _ -> failwith "Proof_prep.normalize"
