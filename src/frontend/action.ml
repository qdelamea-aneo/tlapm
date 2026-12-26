(* Translation of an obligation about actions to a first-order obligation.

1. `UNCHANGED`, `[A]_v` and `<<A>>_v` are replaced by their definitions.
2. Primes, `[]` and `<>` are distributed over the operators that commute
   with them (`Symbol_commute`): primes over those that are Leibniz.
3. What remains under a prime or a modal operator is replaced by a symbol
   (`Coalesce`): `x'` for a declared `x` by an identifier, and any other
   expression by a symbol that identifies the expression.

Copyright (C) 2013-2019 INRIA and Microsoft Corporation
*)
open Ext
open Property

open Expr.T
open Proof.T

open Symbol_commute
open Coalesce

module B = Builtin

let expand_prime_defs scx ob =
  let ob = Expr.Tla_norm.expand_action scx ob in
  let ob = Expr.Tla_norm.expand_unchanged scx ob in
  ob

(** Aux functions for commuting symbols **)

(* all symbols must be idempotent? *)

(* Whether the prime of the application of the operator `Ix n` to `args` can
be applied to the operator and to the arguments. The conditions are those
under which `Coalesce` keeps an argument of the application without prime. *)
let prime_distributes cx n args =
  let n_args = List.length args in
  let hyp = get_val_from_id cx n in
  let leibniz i = match hyp.core with
    | Defn ({core = Operator _} as op, _, _, _) ->
        Expr.SubstOp.has_substitutive op
          && Expr.SubstOp.get_substitutive_arg op (n_args - 1 - i)
    | Fresh (_, _, Constant, _) -> true
    | _ -> false in
  let rigid arg = Coalesce.is_rigid cx (Expr.Levels.compute_level cx arg) in
  List.for_all Fun.id (List.mapi (fun i arg ->
    not (Coalesce.is_non_leibniz_operator cx arg)
    && (leibniz i || rigid arg)) args)

(* Prime commuter:
  * prime is commuted over an application only where the operator is Leibniz,
  * see `prime_distributes`; otherwise the primed application is coalesced.
  * prime should not commute over other structures like sequents, etc.
  * *)
let prime_commuter =
  let prime e = Apply (Internal Builtin.Prime @@ e, [e]) @@ e in
  object (self)
    inherit [int] Expr.Visit.map_visible_hyp as super
    method expr ((base_depth, cx) as scx) e =
      match e.core with
       | Ix n -> begin
           let bound_here = n <= Deque.size cx - base_depth in
           match (get_val_from_id cx n).core with
           | Fresh (_, _, Constant, _) -> e
           | Fresh (_, _, Unknown, _) when bound_here -> e
           | Defn ({core = Operator (_,op)}, _, _, _) when
           ((Expr.Levels.get_level op) = 0) -> e
           | _ -> prime e
         end
       | Apply ({core=Internal ENABLED; _}, _)
       | Opaque _ | Sequent _ | Let _ ->
          prime e
       (* `D(e)'` is a function of the value of `e'` only if `D` is Leibniz
       in this argument: `ENABLED (p' # p)` is not in `p`. *)
       | Apply ({core=Ix n; _}, args)
              when not (prime_distributes cx n args) ->
          prime e
       | Apply ({core=Internal
              (UNCHANGED | Cdot |
               Leadsto | Actplus | Box _ | Diamond); _}, _)
       | Tquant _ | Sub _ | Tsub _ | Fair _ ->
          assert false
       | _ -> super#expr scx e
  end

(* Box commuter:
  * Box commutes with conjunctions and universal quantifiers with constant-level domains
  * Box should be cancelled over constant expressions
  * *)
let box_commuter =
  let box e = Apply (Internal (Builtin.Box true) @@ e, [e]) @@ e in
  object (self)
    inherit [int] Expr.Visit.map_visible_hyp as super
    method expr ((_, cx) as scx) e =
      (* all constant expression cancel the modality *)
      if Coalesce.is_rigid cx e then e
      else match e.core with
      (* Conjunctions *)
      | Apply ({core = Internal Builtin.Conj}, _)
      | Tquant (Forall, _,_) ->
          super#expr scx e
      (* The generic visitor also visits domains. Keep the whole quantifier
         boxed if a domain is not constant-level, rather than applying [] to it. *)
      | Quant (Forall, bounds, _) when List.for_all (function
          | _, _, Domain dom -> Coalesce.is_rigid cx dom
          | _, _, (No_domain | Ditto) -> true) bounds ->
          super#expr scx e
      | _ -> box e
  end

(* Diamond commuter:
  * Diamond commutes with disjunctions and existential quantifiers with constant-level domains
  * Dia should be cancelled over constant expressions
  * *)
let dia_commuter =
  let dia e = Apply (Internal Builtin.Diamond @@ e, [e]) @@ e in
  object (self)
    inherit [int] Expr.Visit.map_visible_hyp as super
    method expr ((_, cx) as scx) e =
      (* all constant expression cancel the modality *)
      if Coalesce.is_rigid cx e then e
      else match e.core with
      (* Disjunctions *)
      | Apply ({core = Internal Builtin.Disj}, _)
      | Tquant (Exists, _,_) ->
          super#expr scx e
      (* As with [], only descend when all domains are constant-level. *)
      | Quant (Exists, bounds, _) when List.for_all (function
          | _, _, Domain dom -> Coalesce.is_rigid cx dom
          | _, _, (No_domain | Ditto) -> true) bounds ->
          super#expr scx e
      | _ -> dia e
  end

(* general functions for commuting symbols
 * *)
let apply_stripper = function
  | {core = Apply(_,[e])} -> e
  | _ -> failwith "apply_stripper can be applied only to mondaic applications"


let mymap =
  let m = SymbolMap.empty in
  let m = SymbolMap.add (noprops (Apply (noprops (Internal Builtin.Prime), [])))
  (prime_commuter, apply_stripper) m in
  let m = SymbolMap.add (noprops (Apply (noprops (Internal (Builtin.Box true)), [])))
  (box_commuter, apply_stripper) m in
  let m = SymbolMap.add (noprops (Apply (noprops (Internal Builtin.Diamond), [])))
  (dia_commuter, apply_stripper) m in
  m

(* END of aux functions section *)


let process_eob ob =
  let cx = Deque.empty in
  let scx = ((), cx) in
  let ob = Expr.Levels.compute_level cx ob in
  let ob = Expr.SubstOp.compute_subst cx ob in
  let ob = expand_prime_defs scx ob in
  let ob = symbol_commute mymap ob in
  let ob = coalesce_modal cx ob in
  ob

let process_obligation ob =
  match (process_eob (noprops (Sequent ob.obl.core))).core
  with
  | Sequent sq -> { ob with obl = { ob.obl with core = sq } }
  | _ -> failwith "Proof_prep.normalize"
