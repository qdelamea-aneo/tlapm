(* Search for the witnesses that `Ee_checker.check` asks for.
   Not trusted: see the interface. *)

open Ee_checker.Ee_checker

let nat = Ee_translate.nat
let rec int = function Zero_nat -> 0 | Suc n -> 1 + int n

exception No

(* [lower d r e]: the term [e], found under [d] variable binders and [r] rigid
   binders, moved out of their scope; raises [No] if it mentions them. *)
let lower d r e =
  let rec go d r cd cr e =
    let f = go d r cd cr in
    match e with
    | TVar i -> let i = int i in
      if i < cd then e else if i < cd + d then raise No else TVar (nat (i - d))
    | TRigid i -> let i = int i in
      if i < cr then e else if i < cr + r then raise No else TRigid (nat (i - r))
    | TParam (l, k, p) -> if int k < cd + d then raise No else TParam (l, nat (int k - d), p)
    | TBool _ -> e
    | TOp (s, es) -> TOp (s, List.map f es)
    | TBind (s, n, ds, b) -> TBind (s, n, List.map f ds, go d r cd (cr + int n) b)
    | TEq (a, b) -> TEq (f a, f b)
    | TNot a -> TNot (f a)
    | TAnd (a, b) -> TAnd (f a, f b)
    | TOr (a, b) -> TOr (f a, f b)
    | TImp (a, b) -> TImp (f a, f b)
    | TPrime a -> TPrime (f a)
    | TEnabled a -> TEnabled (f a)
    | TSquare (a, v) -> TSquare (f a, f v)
    | TBox a -> TBox (f a)
    | TEE a -> TEE (go d r (cd + 1) cr a)
  in
  if d = 0 && r = 0 then e else go d r 0 0 e

(* The conjunction (disjunction) of [c], which is nested to the right, and [e]. *)
let rec append op c e = match c with
  | (TAnd (a, b) | TOr (a, b)) when op a b = c -> op a (append op b e)
  | _ -> op c e

(* First-order matching.  The pattern lives in the scope of [k] variables to be
   instantiated; the instance does not.  [sub.(i)] is the term for `TVar i`. *)
let matching k (sub : tm option array) pat inst =
  let bind i t = match sub.(i) with
    | None -> sub.(i) <- Some t
    | Some u -> if not (same u t) then raise No
  in
  let rec go d r pat inst = match pat, inst with
    | TVar i, _ ->
      let i = int i in
      if i < d then (if inst <> pat then raise No)
      else if i < d + k then bind (i - d) (lower d r inst)
      else if inst <> TVar (nat (i - k)) then raise No
    | TParam (l, n, p), TParam (l', n', p') ->
      if not (l = l' && p = p' && int n = int n' + k) then raise No
    | TOp (s, es), TOp (t, fs) when s = t && List.length es = List.length fs ->
      List.iter2 (go d r) es fs
    | TBind (s, n, ds, b), TBind (t, m, cs, c)
      when s = t && n = m && List.length ds = List.length cs ->
      List.iter2 (go d r) ds cs; go d (r + int n) b c
    | TEq (a, b), TEq (c, e) ->
      let saved = Array.copy sub in
      (try go d r a c; go d r b e
       with No -> Array.blit saved 0 sub 0 k; go d r a e; go d r b c)
    | TNot a, TNot b | TPrime a, TPrime b | TEnabled a, TEnabled b | TBox a, TBox b -> go d r a b
    | TEE a, TEE b -> go (d + 1) r a b
    | TAnd (a, b), TAnd (c, e) ->
      junction d r (fun e f -> TAnd (e, f)) a b c e
    | TOr (a, b), TOr (c, e) ->
      junction d r (fun e f -> TOr (e, f)) a b c e
    | TImp (a, b), TImp (c, e)
    | TSquare (a, b), TSquare (c, e) -> go d r a c; go d r b e
    | (TRigid _ | TBool _), _ when pat = inst -> ()
    | _ -> raise No
  (* `a /\ b` against `c /\ e`, both nested to the right: a variable `a` can
  also be the conjunction of `c` and the first conjuncts of `e`. *)
  and junction d r op a b c e =
    let saved = Array.copy sub in
    try go d r a c; go d r b e
    with No ->
      Array.blit saved 0 sub 0 k;
      match a, e with
      | TVar i, (TAnd (e1, e2) | TOr (e1, e2))
        when d <= int i && int i < d + k && op e1 e2 = e ->
          junction d r op a b (append op c e1) e2
      | _ -> raise No
  in
  go 0 0 pat inst

let mentions k p =
  let rec has d = function
    | TVar i -> let i = int i in d <= i && i < d + k
    | TRigid _ | TParam _ | TBool _ -> false
    | TOp (_, es) -> List.exists (has d) es
    | TBind (_, _, ds, b) -> List.exists (has d) ds || has d b
    | TNot a | TPrime a | TEnabled a | TBox a -> has d a
    | TEE a -> has (d + 1) a
    | TEq (a, b) | TAnd (a, b) | TOr (a, b) | TImp (a, b) | TSquare (a, b) ->
        has d a || has d b
  in
  has 0 p

exception Gave_up

let max_attempts = 20000

(* The instances of the patterns that are among the facts: [try_ sub] is
   called for each way to match every pattern that mentions a variable to be
   instantiated with one of the facts, until it returns a result. *)
let search k pats facts (try_ : tm option array -> 'a option) : 'a option =
  let attempts = ref 0 in
  let rec go sub = function
    | [] -> try_ sub
    | p :: ps ->
        List.find_map begin fun f ->
          incr attempts;
          if !attempts > max_attempts then raise Gave_up;
          let sub = Array.copy sub in
          match matching k sub p f with
          | () -> go sub ps
          | exception No -> None
        end facts
  in
  go (Array.make k None) (List.filter (mentions k) pats)

(* The witnesses in the order of the quantifiers. A variable that does not
   occur can have any value. *)
let to_list sub =
  List.rev_map (function Some t -> t | None -> TBool true) (Array.to_list sub)

(* The body of [n], ..., 1 quantifiers. *)
let bodies strip g =
  let rec go n acc = match strip (nat n) g with
    | Some b -> go (n + 1) ((n, b) :: acc)
    | None -> acc in
  go 1 []


type request = EEIntro | EEElim | AAIntro | AAElim | Trace | Insert

let find (rq : request) (ob : obligation) : rule option =
  let Obligation (hyps, goal) = ob in
  let attempt r = if check r ob then Some r else None in
  let first = List.find_map in
  let intro (ants, g) =
    let bodies = bodies ee_body g in
    let direct (k, body) =
      search k (conjuncts body) (available hyps ants)
        (fun s -> attempt (Ee_checker.Ee_checker.EEIntro (to_list s)))
    and from (k, _) =
      let equations hs =
        let sub = Array.make k None in
        List.iter begin function
          | TBox (TEq (a, b)) ->
              let name x t = match x with
                | TVar i when int i < k && sub.(int i) = None ->
                    (try sub.(int i) <- Some (lower k 0 t) with No -> ())
                | _ -> ()
              in
              name a b; name b a
          | _ -> ()
        end hs;
        sub
      in
      first begin fun (_, (k', (hs, _))) ->
        if int k' <> k then None else
          let s = equations hs in
          if Array.mem None s then None
          else attempt (EEIntroFrom (to_list s))
      end (sequents hyps)
    in
    (* the second form is tried also when the search of the first gives up *)
    match first direct bodies with
    | Some r -> Some r
    | None -> first from bodies
    | exception Gave_up ->
        begin match first from bodies with
          | Some r -> Some r
          | None -> raise Gave_up
        end
  in
  let elim (ants, g) =
    first begin fun a ->
      first begin fun (k, body) ->
        search k [body] [g]
          (fun s -> attempt (Ee_checker.Ee_checker.AAElim (to_list s)))
      end (bodies aa_body a)
    end (available hyps ants)
  in
  match rq with
  | EEIntro -> first intro (List.rev (readings goal))
  | AAElim -> first elim (List.rev (readings goal))
  | EEElim -> attempt Ee_checker.Ee_checker.EEElim
  | AAIntro -> attempt Ee_checker.Ee_checker.AAIntro
  | Trace -> attempt TraceAxiom
  | Insert -> attempt InsertAxiom

let closest (hyps : hyp list) (ants : tm list) (g : tm) =
  let av = available hyps ants in
  let regrouped = List.map regroup av in
  let missing es = match ee_instance es g with
    | Some f ->
        Some (es, List.filter (fun c -> not (among c regrouped))
                    (conjuncts (regroup f)))
    | None -> None in
  let better a b = match a, b with
    | Some (_, m), Some (_, m') when List.length m' < List.length m -> b
    | None, _ -> b
    | _ -> a in
  match bodies ee_body g with
  | [] -> None
  | (k, body) :: _ ->
      (* each conjunct in turn is matched with the first fact that agrees
         with the choices made so far *)
      let greedy = Array.make k None in
      List.iter begin fun p ->
        ignore (List.exists begin fun f ->
          let sub = Array.copy greedy in
          match matching k sub p f with
          | () -> Array.blit sub 0 greedy 0 k; true
          | exception No -> false
        end av)
      end (List.filter (mentions k) (conjuncts body));
      (* then all the declared variables that occur in the facts *)
      let candidates =
        List.sort_uniq compare (List.concat_map begin fun f ->
          let rec vars d = function
            | TVar i -> let i = int i in if i >= d then [TVar (nat (i - d))] else []
            | TRigid _ | TParam _ | TBool _ -> []
            | TOp (_, es) -> List.concat_map (vars d) es
            | TBind (_, _, ds, b) -> List.concat_map (vars d) (b :: ds)
            | TNot a | TPrime a | TEnabled a | TBox a -> vars d a
            | TEE a -> vars (d + 1) a
            | TEq (a, b) | TAnd (a, b) | TOr (a, b) | TImp (a, b)
            | TSquare (a, b) -> vars d a @ vars d b in
          vars 0 f
        end av) in
      let unknown = List.length
          (List.filter Option.is_none (Array.to_list greedy)) in
      let rec complete = function
        | [] -> [[]]
        | Some t :: ts -> List.map (fun ts -> t :: ts) (complete ts)
        | None :: ts ->
            let rest = complete ts in
            List.concat_map (fun c -> List.map (fun ts -> c :: ts) rest)
              candidates in
      let count = float (List.length candidates) ** float unknown in
      if count > 1000. then None
      else
        List.fold_left (fun best ts -> better best (missing (List.rev ts)))
          None (complete (Array.to_list greedy))
