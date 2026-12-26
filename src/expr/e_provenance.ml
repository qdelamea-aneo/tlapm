(* Provenance of the hypotheses of a proof obligation. See the interface. *)
open Property
open E_t


let derived : unit pfuncs =
  Property.make "Expr.Provenance.derived"

let mark_derived (h : hyp) : hyp =
  match h.core with
  | Fact _ -> assign h derived ()
  | Fresh _ | FreshTuply _ | Flex _ | Defn _ -> h

let mark_assumed (h : hyp) : hyp = remove h derived

let is_derived (h : hyp) : bool =
  match h.core with
  | Fact _ -> has h derived
  | Fresh _ | FreshTuply _ | Flex _ | Defn _ -> false

type proved = Proved

let proved (h : hyp) : proved option =
  if is_derived h then Some Proved else None


type assumption = {
  cx : ctx ;
  formula : expr ;
  origin : hyp ;
}

let assumption (cx : ctx) (h : hyp) : assumption option =
  match h.core with
  | Fact (e, _, _) ->
      if is_derived h then None
      else Some { cx = cx ; formula = e ; origin = h }
  | Fresh (_, _, _, Bounded (dom, _)) ->
      (* `c \in S` in the context that includes the declaration of `c`. The
         formula does not get the properties of `h`: the level of the
         declaration, for example, is not the level of the formula. *)
      let dom = E_subst.app_expr (E_subst.shift 1) dom in
      let formula = noprops (Apply (
          noprops (Internal Builtin.Mem), [noprops (Ix 1) ; dom])) in
      Some { cx = Deque.snoc cx h ; formula = formula ; origin = h }
  | Fresh (_, _, _, Unbounded) | Flex _ | Defn _ -> None
  | FreshTuply _ ->
      failwith "Expr.Provenance.assumptions: declaration of a tuple"

let assumptions (hyps : hyp Deque.dq) : assumption list =
  let add (cx, found) h =
    (Deque.snoc cx h, Option.to_list (assumption cx h) @ found) in
  let (_, found) = Deque.fold_left add (Deque.empty, []) hyps in
  List.rev found


(****************************************************************************)

let%test_module "provenance" = (module struct
  let x = noprops "x"
  let fact e = noprops (Fact (e, Visible, Always))
  let ix n = noprops (Ix n)
  let declare k dom = noprops (Fresh (x, Shape_expr, k, dom))
  let count hs = List.length (assumptions (Deque.of_list hs))

  let%test "only a fact can be derived" =
    is_derived (mark_derived (fact (ix 1)))
    && not (is_derived (fact (ix 1)))
    && not (is_derived (mark_derived (noprops (Flex x))))

  let%test "an assumption is not marked, whatever its node was before" =
    let h = mark_derived (fact (ix 1)) in
    not (is_derived (mark_assumed h))
    && not (is_derived (mark_assumed (Fact (ix 1, Hidden, Now) @@ h)))

  let%test "derived facts are not assumptions" =
    count [ noprops (Flex x) ; mark_derived (fact (ix 1)) ] = 0
    && count [ noprops (Flex x) ; fact (ix 1) ] = 1

  let%test "hidden facts and domains are assumptions" =
    count [ noprops (Flex x) ;
            noprops (Fact (ix 1, Hidden, Always)) ;
            declare Constant (Bounded (ix 2, Hidden)) ;
            declare Constant Unbounded ] = 2

  let%test "the assumption of a declaration is in the scope of the name" =
    match assumptions (Deque.of_list
        [ noprops (Flex x) ; declare Constant (Bounded (ix 1, Visible)) ]) with
    | [ { cx ; formula =
          { core = Apply ({ core = Internal Builtin.Mem },
                          [ { core = Ix 1 } ; { core = Ix 2 } ]) } } ] ->
        Deque.size cx = 2
    | _ -> false

  let%test "the assumption of a declaration has no property of it" =
    let p : unit pfuncs = Property.make "Expr.Provenance.test" in
    let h = assign (declare Constant (Bounded (ix 1, Visible))) p () in
    match assumptions (Deque.of_list [ noprops (Flex x) ; h ]) with
    | [a] -> not (has a.formula p) && has a.origin p
    | _ -> false

  let%test "the declaration of a tuple is refused" =
    match count [ noprops (FreshTuply ([x ; x], Unbounded)) ] with
    | _ -> false
    | exception Failure _ -> true
end)
