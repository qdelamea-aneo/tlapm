(* Search for the witnesses that `Ee_checker.check` asks for.

   NOTHING HERE IS TRUSTED.  This module proposes certificates (values of the
   type `rule`); `check` accepts or refuses them.  An error here can only make
   a correct step fail. *)

open Ee_checker.Ee_checker

let rec nat n = if n <= 0 then Zero_nat else Suc (nat (n - 1))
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
    | TAnd (a, b), TAnd (c, e) | TOr (a, b), TOr (c, e) | TImp (a, b), TImp (c, e)
    | TSquare (a, b), TSquare (c, e) -> go d r a c; go d r b e
    | (TRigid _ | TBool _), _ when pat = inst -> ()
    | _ -> raise No
  in
  go 0 0 pat inst

(* All the ways to match the patterns, each with one of the facts, at most [budget]
   tries.  A pattern without variables to instantiate brings no information. *)
let solutions k pats facts : tm option array list =
  let budget = ref 20000 and found = ref [] in
  let mentions p =
    let rec has d = function
      | TVar i -> let i = int i in d <= i && i < d + k
      | TRigid _ | TParam _ | TBool _ -> false
      | TOp (_, es) -> List.exists (has d) es
      | TBind (_, _, ds, b) -> List.exists (has d) ds || has d b
      | TNot a | TPrime a | TEnabled a | TBox a -> has d a
      | TEE a -> has (d + 1) a
      | TEq (a, b) | TAnd (a, b) | TOr (a, b) | TImp (a, b) | TSquare (a, b) -> has d a || has d b
    in
    has 0 p
  in
  let rec go sub = function
    | [] -> if List.length !found < 50 then found := Array.copy sub :: !found
    | p :: ps ->
      List.iter begin fun f ->
        decr budget;
        if !budget > 0 then begin
          let sub' = Array.copy sub in
          match matching k sub' p f with
          | () -> go sub' ps
          | exception No -> ()
        end
      end facts
  in
  go (Array.make k None) (List.filter mentions pats);
  List.rev !found

(* The witnesses in the order of the quantifiers; a variable that does not occur can have any value. *)
let to_list sub =
  List.rev_map (function Some t -> t | None -> TBool true) (Array.to_list sub)

let rec binders strip g n =
  match strip (nat (n + 1)) g with Some _ -> binders strip g (n + 1) | None -> n

let get = function Some x -> x | None -> assert false

let first f xs =
  List.fold_left (fun acc x -> match acc with Some _ -> acc | None -> f x) None xs

type request = Eeintro | Eeelim | Aaintro | Aaelim | Trace | Insert

(* A certificate that `check` accepts, if this module finds one. *)
let find (rq : request) (ob : obligation) : rule option =
  let Obligation (hyps, goal) = ob in
  let attempt r = if check r ob then Some r else None in
  let intro (ants, g) =
    let k = binders ee_body g 0 in
    let upto = List.init k (fun i -> k - i) in
    let direct k =
      let body = get (ee_body (nat k) g) in
      first (fun s -> attempt (EEIntro (to_list s)))
        (solutions k (conjuncts body) (available hyps ants))
    and from k =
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
          if Array.mem None s then None else attempt (EEIntroFrom (to_list s))
      end (sequents hyps)
    in
    match first direct upto with Some r -> Some r | None -> first from upto
  in
  let elim (ants, g) =
    first begin fun a ->
      let k = binders aa_body a 0 in
      first begin fun k ->
        let body = get (aa_body (nat k) a) in
        first (fun s -> attempt (AAElim (to_list s))) (solutions k [body] [g])
      end (List.init k (fun i -> k - i))
    end (available hyps ants)
  in
  match rq with
  | Eeintro -> first intro (List.rev (readings goal))
  | Aaelim -> first elim (List.rev (readings goal))
  | Eeelim -> attempt EEElim
  | Aaintro -> attempt AAIntro
  | Trace -> attempt TraceAxiom
  | Insert -> attempt InsertAxiom
