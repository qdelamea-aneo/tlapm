(* GENERATED FILE, DO NOT EDIT.
   Isabelle has generated this code from the definitions of the theories in
   verified/temporal_quantifiers/checker, where the soundness of `check` is
   proved (theorem `checker_sound`).
   To write this file again:   verified/temporal_quantifiers/export.sh
   To compare it with what Isabelle generates:   export.sh --check
     (or: dune build @verified)
   Digest of checker/Syntax.thy, Checker.thy, Checker_Export.thy: 521067a55f54ae992327dd3319dec3c2
   Digest of the code after the attribute below: b3a24c65eb5894a907823154f78ac30f *)
[@@@ocaml.warning "-a"]

module Ee_checker : sig
  type nat = Zero_nat | Suc of nat
  type num
  type param_level = PState | PAction | PTemporal
  type sym = Num of string | Plus | Minus | Nats | In | SetMinus | Enum | Tuple
    | Apply | If | Name of string
  type tm = TVar of nat | TRigid of nat | TParam of param_level * nat * nat |
    TBool of bool | TOp of sym * tm list | TBind of sym * nat * tm list * tm |
    TEq of tm * tm | TNot of tm | TAnd of tm * tm | TOr of tm * tm |
    TImp of tm * tm | TPrime of tm | TEnabled of tm | TSquare of tm * tm |
    TBox of tm | TEE of tm
  type hyp = Assumed of bool * tm | Derived of tm list * nat * tm list * tm
  type rule = EEIntro of tm list | EEIntroFrom of tm list | EEElim | AAIntro |
    AAElim of tm list | TraceAxiom | InsertAxiom
  type obligation = Obligation of hyp list * tm
  val level : tm -> nat
  val si : tm -> bool
  val wf : nat -> tm -> bool
  val same : tm -> tm -> bool
  val conjuncts : tm -> tm list
  val among : tm -> tm list -> bool
  val mk_AA : tm -> tm
  val mk_dia_angle : tm -> tm -> tm
  val mk_angle : tm -> tm -> tm
  val mk_dia : tm -> tm
  val mk_SF : tm -> tm -> tm
  val mk_WF : tm -> tm -> tm
  val insert_formula : tm
  val mk_neq : tm -> tm -> tm
  val trace_formula : tm
  val allowed : tm -> tm -> bool
  val replace : nat -> tm -> tm -> tm
  val ee_instance : tm list -> tm -> tm option
  val assumptions : hyp list -> tm list
  val aa_instance : tm list -> tm -> tm option
  val context_si : hyp list -> tm list -> bool
  val available : hyp list -> tm list -> tm list
  val readings : tm -> (tm list * tm) list
  val sequents : hyp list -> (tm list * (nat * (tm list * tm))) list
  val lifts : nat -> tm -> tm
  val outside : tm list -> nat -> tm -> bool
  val ee_body : nat -> tm -> tm option
  val aa_body : nat -> tm -> tm option
  val regroup : tm -> tm
  val names : tm list -> tm -> bool
  val check : rule -> obligation -> bool
end = struct

type nat = Zero_nat | Suc of nat;;

let rec plus_nata x0 n = match x0, n with Suc m, n -> plus_nata m (Suc n)
                    | Zero_nat, n -> n;;

type 'a plus = {plus : 'a -> 'a -> 'a};;
let plus _A = _A.plus;;

let plus_nat = ({plus = plus_nata} : nat plus);;

type 'a zero = {zero : 'a};;
let zero _A = _A.zero;;

let zero_nat = ({zero = Zero_nat} : nat zero);;

let rec less_eq_nat x0 n = match x0, n with Suc m, n -> less_nat m n
                      | Zero_nat, n -> true
and less_nat m x1 = match m, x1 with m, Suc n -> less_eq_nat m n
               | n, Zero_nat -> false;;

type 'a ord = {less_eq : 'a -> 'a -> bool; less : 'a -> 'a -> bool};;
let less_eq _A = _A.less_eq;;
let less _A = _A.less;;

let ord_nat = ({less_eq = less_eq_nat; less = less_nat} : nat ord);;

type 'a semigroup_add = {plus_semigroup_add : 'a plus};;

type 'a monoid_add =
  {semigroup_add_monoid_add : 'a semigroup_add; zero_monoid_add : 'a zero};;

let semigroup_add_nat = ({plus_semigroup_add = plus_nat} : nat semigroup_add);;

let monoid_add_nat =
  ({semigroup_add_monoid_add = semigroup_add_nat; zero_monoid_add = zero_nat} :
    nat monoid_add);;

type num = One | Bit0 of num | Bit1 of num;;

type param_level = PState | PAction | PTemporal;;

type sym = Num of string | Plus | Minus | Nats | In | SetMinus | Enum | Tuple |
  Apply | If | Name of string;;

type tm = TVar of nat | TRigid of nat | TParam of param_level * nat * nat |
  TBool of bool | TOp of sym * tm list | TBind of sym * nat * tm list * tm |
  TEq of tm * tm | TNot of tm | TAnd of tm * tm | TOr of tm * tm |
  TImp of tm * tm | TPrime of tm | TEnabled of tm | TSquare of tm * tm |
  TBox of tm | TEE of tm;;

type hyp = Assumed of bool * tm | Derived of tm list * nat * tm list * tm;;

type rule = EEIntro of tm list | EEIntroFrom of tm list | EEElim | AAIntro |
  AAElim of tm list | TraceAxiom | InsertAxiom;;

type obligation = Obligation of hyp list * tm;;

let rec id x = (fun xa -> xa) x;;

let rec comp f g = (fun x -> f (g x));;

let rec nth x0 x1 = match x0, x1 with x :: xs, Suc n -> nth xs n
              | x :: xs, Zero_nat -> x;;

let rec maps f x1 = match f, x1 with f, [] -> []
               | f, x :: xs -> f x @ maps f xs;;

let rec null = function [] -> true
               | x :: xs -> false;;

let rec equal_param_level
  x0 x1 = match x0, x1 with PAction, PTemporal -> false
    | PTemporal, PAction -> false
    | PState, PTemporal -> false
    | PTemporal, PState -> false
    | PState, PAction -> false
    | PAction, PState -> false
    | PTemporal, PTemporal -> true
    | PAction, PAction -> true
    | PState, PState -> true;;

let rec equal_nat x0 x1 = match x0, x1 with Zero_nat, Suc x2 -> false
                    | Suc x2, Zero_nat -> false
                    | Suc x2, Suc y2 -> equal_nat x2 y2
                    | Zero_nat, Zero_nat -> true;;

let rec list_all p x1 = match p, x1 with p, [] -> true
                   | p, x :: xs -> p x && list_all p xs;;

let one_nat : nat = Suc Zero_nat;;

let rec nat_of_num
  = function Bit1 n -> (let m = nat_of_num n in Suc (plus_nata m m))
    | Bit0 n -> (let m = nat_of_num n in plus_nata m m)
    | One -> one_nat;;

let rec max _A a b = (if less_eq _A a b then b else a);;

let rec prime_level
  l = (if equal_nat l Zero_nat then Zero_nat
        else (if equal_nat l one_nat then nat_of_num (Bit0 One)
               else nat_of_num (Bit1 One)));;

let rec param_lv = function PState -> one_nat
                   | PAction -> nat_of_num (Bit0 One)
                   | PTemporal -> nat_of_num (Bit1 One);;

let rec max_list = function [] -> Zero_nat
                   | l :: ls -> max ord_nat l (max_list ls);;

let rec map f x1 = match f, x1 with f, [] -> []
              | f, x21 :: x22 -> f x21 :: map f x22;;

let rec level
  = function TVar i -> one_nat
    | TRigid i -> Zero_nat
    | TParam (l, k, p) -> param_lv l
    | TBool b -> Zero_nat
    | TOp (s, es) -> max_list (map level es)
    | TBind (s, n, ds, e) -> max ord_nat (max_list (map level ds)) (level e)
    | TEq (a, b) -> max ord_nat (level a) (level b)
    | TNot f -> level f
    | TAnd (f, g) -> max ord_nat (level f) (level g)
    | TOr (f, g) -> max ord_nat (level f) (level g)
    | TImp (f, g) -> max ord_nat (level f) (level g)
    | TPrime e -> prime_level (level e)
    | TEnabled a ->
        (if less_eq_nat (level a) (nat_of_num (Bit0 One)) then one_nat
          else nat_of_num (Bit1 One))
    | TSquare (a, v) -> max ord_nat (level a) (prime_level (level v))
    | TBox f -> nat_of_num (Bit1 One)
    | TEE f -> nat_of_num (Bit1 One);;

let rec is_square
  = function
    TSquare (a, v) ->
      less_eq_nat (level a) (nat_of_num (Bit0 One)) &&
        less_eq_nat (level v) one_nat
    | TVar v -> false
    | TRigid v -> false
    | TParam (v, va, vb) -> false
    | TBool v -> false
    | TOp (v, va) -> false
    | TBind (v, va, vb, vc) -> false
    | TEq (v, va) -> false
    | TNot v -> false
    | TAnd (v, va) -> false
    | TOr (v, va) -> false
    | TImp (v, va) -> false
    | TPrime v -> false
    | TEnabled v -> false
    | TBox v -> false
    | TEE v -> false;;

let rec si
  = function TVar i -> true
    | TRigid i -> true
    | TParam (l, k, p) -> equal_param_level l PState
    | TBool b -> true
    | TOp (s, es) -> list_all (fun b -> b) (map si es)
    | TBind (s, n, ds, e) -> list_all (fun b -> b) (map si ds) && si e
    | TEq (a, b) -> si a && si b
    | TNot f -> si f
    | TAnd (f, g) -> si f && si g
    | TOr (f, g) -> si f && si g
    | TImp (f, g) -> si f && si g
    | TPrime e -> equal_nat (level e) Zero_nat
    | TEnabled a -> less_eq_nat (level a) (nat_of_num (Bit0 One))
    | TSquare (a, v) -> false
    | TBox f -> si f || is_square f
    | TEE f -> si f;;

let rec wf
  d x1 = match d, x1 with d, TVar i -> true
    | d, TRigid i -> true
    | d, TParam (l, k, p) -> less_eq_nat d k
    | d, TBool b -> true
    | d, TOp (s, es) -> list_all (fun b -> b) (map (wf d) es)
    | d, TBind (s, n, ds, e) -> list_all (fun b -> b) (map (wf d) ds) && wf d e
    | d, TEq (a, b) -> wf d a && wf d b
    | d, TNot f -> wf d f
    | d, TAnd (f, g) -> wf d f && wf d g
    | d, TOr (f, g) -> wf d f && wf d g
    | d, TImp (f, g) -> wf d f && wf d g
    | d, TPrime e -> wf d e
    | d, TEnabled a -> wf d a
    | d, TSquare (a, v) -> wf d a && wf d v
    | d, TBox f -> wf d f
    | d, TEE f -> si f && wf (Suc d) f;;

let rec foldr f x1 = match f, x1 with f, [] -> id
                | f, x :: xs -> comp (f x) (foldr f xs);;

let rec filter
  p x1 = match p, x1 with p, [] -> []
    | p, x :: xs -> (if p x then x :: filter p xs else filter p xs);;

let rec lift
  c x1 = match c, x1 with c, TVar i -> TVar (if less_nat i c then i else Suc i)
    | c, TRigid i -> TRigid i
    | c, TParam (l, k, p) -> TParam (l, Suc k, p)
    | c, TBool b -> TBool b
    | c, TOp (s, es) -> TOp (s, map (lift c) es)
    | c, TBind (s, n, ds, e) -> TBind (s, n, map (lift c) ds, lift c e)
    | c, TEq (a, b) -> TEq (lift c a, lift c b)
    | c, TNot f -> TNot (lift c f)
    | c, TAnd (f, g) -> TAnd (lift c f, lift c g)
    | c, TOr (f, g) -> TOr (lift c f, lift c g)
    | c, TImp (f, g) -> TImp (lift c f, lift c g)
    | c, TPrime e -> TPrime (lift c e)
    | c, TEnabled a -> TEnabled (lift c a)
    | c, TSquare (a, v) -> TSquare (lift c a, lift c v)
    | c, TBox f -> TBox (lift c f)
    | c, TEE f -> TEE (lift (Suc c) f);;

let rec equal_bool p pa = match p, pa with p, true -> p
                     | p, false -> not p
                     | true, p -> p
                     | false, p -> not p;;

let rec equal_sym x0 x1 = match x0, x1 with If, Name x11 -> false
                    | Name x11, If -> false
                    | Apply, Name x11 -> false
                    | Name x11, Apply -> false
                    | Apply, If -> false
                    | If, Apply -> false
                    | Tuple, Name x11 -> false
                    | Name x11, Tuple -> false
                    | Tuple, If -> false
                    | If, Tuple -> false
                    | Tuple, Apply -> false
                    | Apply, Tuple -> false
                    | Enum, Name x11 -> false
                    | Name x11, Enum -> false
                    | Enum, If -> false
                    | If, Enum -> false
                    | Enum, Apply -> false
                    | Apply, Enum -> false
                    | Enum, Tuple -> false
                    | Tuple, Enum -> false
                    | SetMinus, Name x11 -> false
                    | Name x11, SetMinus -> false
                    | SetMinus, If -> false
                    | If, SetMinus -> false
                    | SetMinus, Apply -> false
                    | Apply, SetMinus -> false
                    | SetMinus, Tuple -> false
                    | Tuple, SetMinus -> false
                    | SetMinus, Enum -> false
                    | Enum, SetMinus -> false
                    | In, Name x11 -> false
                    | Name x11, In -> false
                    | In, If -> false
                    | If, In -> false
                    | In, Apply -> false
                    | Apply, In -> false
                    | In, Tuple -> false
                    | Tuple, In -> false
                    | In, Enum -> false
                    | Enum, In -> false
                    | In, SetMinus -> false
                    | SetMinus, In -> false
                    | Nats, Name x11 -> false
                    | Name x11, Nats -> false
                    | Nats, If -> false
                    | If, Nats -> false
                    | Nats, Apply -> false
                    | Apply, Nats -> false
                    | Nats, Tuple -> false
                    | Tuple, Nats -> false
                    | Nats, Enum -> false
                    | Enum, Nats -> false
                    | Nats, SetMinus -> false
                    | SetMinus, Nats -> false
                    | Nats, In -> false
                    | In, Nats -> false
                    | Minus, Name x11 -> false
                    | Name x11, Minus -> false
                    | Minus, If -> false
                    | If, Minus -> false
                    | Minus, Apply -> false
                    | Apply, Minus -> false
                    | Minus, Tuple -> false
                    | Tuple, Minus -> false
                    | Minus, Enum -> false
                    | Enum, Minus -> false
                    | Minus, SetMinus -> false
                    | SetMinus, Minus -> false
                    | Minus, In -> false
                    | In, Minus -> false
                    | Minus, Nats -> false
                    | Nats, Minus -> false
                    | Plus, Name x11 -> false
                    | Name x11, Plus -> false
                    | Plus, If -> false
                    | If, Plus -> false
                    | Plus, Apply -> false
                    | Apply, Plus -> false
                    | Plus, Tuple -> false
                    | Tuple, Plus -> false
                    | Plus, Enum -> false
                    | Enum, Plus -> false
                    | Plus, SetMinus -> false
                    | SetMinus, Plus -> false
                    | Plus, In -> false
                    | In, Plus -> false
                    | Plus, Nats -> false
                    | Nats, Plus -> false
                    | Plus, Minus -> false
                    | Minus, Plus -> false
                    | Num x1, Name x11 -> false
                    | Name x11, Num x1 -> false
                    | Num x1, If -> false
                    | If, Num x1 -> false
                    | Num x1, Apply -> false
                    | Apply, Num x1 -> false
                    | Num x1, Tuple -> false
                    | Tuple, Num x1 -> false
                    | Num x1, Enum -> false
                    | Enum, Num x1 -> false
                    | Num x1, SetMinus -> false
                    | SetMinus, Num x1 -> false
                    | Num x1, In -> false
                    | In, Num x1 -> false
                    | Num x1, Nats -> false
                    | Nats, Num x1 -> false
                    | Num x1, Minus -> false
                    | Minus, Num x1 -> false
                    | Num x1, Plus -> false
                    | Plus, Num x1 -> false
                    | Name x11, Name y11 -> ((x11 : string) = y11)
                    | Num x1, Num y1 -> ((x1 : string) = y1)
                    | If, If -> true
                    | Apply, Apply -> true
                    | Tuple, Tuple -> true
                    | Enum, Enum -> true
                    | SetMinus, SetMinus -> true
                    | In, In -> true
                    | Nats, Nats -> true
                    | Minus, Minus -> true
                    | Plus, Plus -> true;;

let rec list_match
  x0 fs = match x0, fs with [], fs -> null fs
    | t :: ts, fs ->
        (match fs with [] -> false | f :: fsa -> t f && list_match ts fsa);;

let rec same
  = function
    TVar i ->
      (fun a ->
        (match a with TVar aa -> equal_nat i aa | TRigid _ -> false
          | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
          | TBind (_, _, _, _) -> false | TEq (_, _) -> false | TNot _ -> false
          | TAnd (_, _) -> false | TOr (_, _) -> false | TImp (_, _) -> false
          | TPrime _ -> false | TEnabled _ -> false | TSquare (_, _) -> false
          | TBox _ -> false | TEE _ -> false))
    | TRigid i ->
        (fun a ->
          (match a with TVar _ -> false | TRigid aa -> equal_nat i aa
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox _ -> false | TEE _ -> false))
    | TParam (l, k, p) ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (m, j, q) ->
              equal_param_level l m && (equal_nat k j && equal_nat p q)
            | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox _ -> false | TEE _ -> false))
    | TBool b ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool aa -> equal_bool b aa
            | TOp (_, _) -> false | TBind (_, _, _, _) -> false
            | TEq (_, _) -> false | TNot _ -> false | TAnd (_, _) -> false
            | TOr (_, _) -> false | TImp (_, _) -> false | TPrime _ -> false
            | TEnabled _ -> false | TSquare (_, _) -> false | TBox _ -> false
            | TEE _ -> false))
    | TOp (s, es) ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false
            | TOp (t, fs) -> equal_sym s t && list_match (map same es) fs
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox _ -> false | TEE _ -> false))
    | TBind (s, n, ds, e) ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (t, m, cs, f) ->
              equal_sym s t &&
                (equal_nat n m && (list_match (map same ds) cs && same e f))
            | TEq (_, _) -> false | TNot _ -> false | TAnd (_, _) -> false
            | TOr (_, _) -> false | TImp (_, _) -> false | TPrime _ -> false
            | TEnabled _ -> false | TSquare (_, _) -> false | TBox _ -> false
            | TEE _ -> false))
    | TEq (a, b) ->
        (fun c ->
          (match c with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false
            | TEq (ca, d) -> same a ca && same b d || same a d && same b ca
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox _ -> false | TEE _ -> false))
    | TNot f ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot aa -> same f aa | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox _ -> false | TEE _ -> false))
    | TAnd (f, g) ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (fa, ga) -> same f fa && same g ga
            | TOr (_, _) -> false | TImp (_, _) -> false | TPrime _ -> false
            | TEnabled _ -> false | TSquare (_, _) -> false | TBox _ -> false
            | TEE _ -> false))
    | TOr (f, g) ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false
            | TOr (fa, ga) -> same f fa && same g ga | TImp (_, _) -> false
            | TPrime _ -> false | TEnabled _ -> false | TSquare (_, _) -> false
            | TBox _ -> false | TEE _ -> false))
    | TImp (f, g) ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (fa, ga) -> same f fa && same g ga | TPrime _ -> false
            | TEnabled _ -> false | TSquare (_, _) -> false | TBox _ -> false
            | TEE _ -> false))
    | TPrime e ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime aa -> same e aa
            | TEnabled _ -> false | TSquare (_, _) -> false | TBox _ -> false
            | TEE _ -> false))
    | TEnabled a ->
        (fun b ->
          (match b with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false
            | TEnabled ba -> same a ba | TSquare (_, _) -> false
            | TBox _ -> false | TEE _ -> false))
    | TSquare (a, v) ->
        (fun b ->
          (match b with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (aa, va) -> same a aa && same v va | TBox _ -> false
            | TEE _ -> false))
    | TBox f ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox aa -> same f aa | TEE _ -> false))
    | TEE f ->
        (fun a ->
          (match a with TVar _ -> false | TRigid _ -> false
            | TParam (_, _, _) -> false | TBool _ -> false | TOp (_, _) -> false
            | TBind (_, _, _, _) -> false | TEq (_, _) -> false
            | TNot _ -> false | TAnd (_, _) -> false | TOr (_, _) -> false
            | TImp (_, _) -> false | TPrime _ -> false | TEnabled _ -> false
            | TSquare (_, _) -> false | TBox _ -> false
            | TEE aa -> same f aa));;

let rec conjuncts = function TAnd (f, g) -> conjuncts f @ conjuncts g
                    | TBool true -> []
                    | TVar v -> [TVar v]
                    | TRigid v -> [TRigid v]
                    | TParam (v, va, vb) -> [TParam (v, va, vb)]
                    | TBool false -> [TBool false]
                    | TOp (v, va) -> [TOp (v, va)]
                    | TBind (v, va, vb, vc) -> [TBind (v, va, vb, vc)]
                    | TEq (v, va) -> [TEq (v, va)]
                    | TNot v -> [TNot v]
                    | TOr (v, va) -> [TOr (v, va)]
                    | TImp (v, va) -> [TImp (v, va)]
                    | TPrime v -> [TPrime v]
                    | TEnabled v -> [TEnabled v]
                    | TSquare (v, va) -> [TSquare (v, va)]
                    | TBox v -> [TBox v]
                    | TEE v -> [TEE v];;

let rec list_ex p x1 = match p, x1 with p, [] -> false
                  | p, x :: xs -> p x || list_ex p xs;;

let rec among f fs = list_ex (same f) fs;;

let rec fire
  av x1 = match av, x1 with
    av, TImp (a, c) ->
      (if list_all (fun aa -> among aa av) (conjuncts a)
        then filter (fun ca -> not (among ca av)) (conjuncts c) else [])
    | av, TVar v -> []
    | av, TRigid v -> []
    | av, TParam (v, va, vb) -> []
    | av, TBool v -> []
    | av, TOp (v, va) -> []
    | av, TBind (v, va, vb, vc) -> []
    | av, TEq (v, va) -> []
    | av, TNot v -> []
    | av, TAnd (v, va) -> []
    | av, TOr (v, va) -> []
    | av, TPrime v -> []
    | av, TEnabled v -> []
    | av, TSquare (v, va) -> []
    | av, TBox v -> []
    | av, TEE v -> [];;

let rec mk_AA f = TNot (TEE (TNot f));;

let rec mk_dia_angle a v = TNot (TBox (TSquare (TNot a, v)));;

let rec mk_angle a v = TAnd (a, TNot (TEq (TPrime v, v)));;

let rec mk_dia f = TNot (TBox (TNot f));;

let rec mk_SF
  v a = TOr (TBox (mk_dia_angle a v),
              mk_dia (TBox (TNot (TEnabled (mk_angle a v)))));;

let rec mk_WF
  v a = TOr (TBox (mk_dia_angle a v),
              TBox (mk_dia (TNot (TEnabled (mk_angle a v)))));;

let rec rlift
  c n x2 = match c, n, x2 with c, n, TVar i -> TVar i
    | c, n, TRigid i -> TRigid (if less_nat i c then i else plus_nata i n)
    | c, n, TParam (l, k, p) -> TParam (l, k, p)
    | c, n, TBool b -> TBool b
    | c, n, TOp (s, es) -> TOp (s, map (rlift c n) es)
    | c, n, TBind (s, m, ds, e) ->
        TBind (s, m, map (rlift c n) ds, rlift (plus_nata c m) n e)
    | c, n, TEq (a, b) -> TEq (rlift c n a, rlift c n b)
    | c, n, TNot f -> TNot (rlift c n f)
    | c, n, TAnd (f, g) -> TAnd (rlift c n f, rlift c n g)
    | c, n, TOr (f, g) -> TOr (rlift c n f, rlift c n g)
    | c, n, TImp (f, g) -> TImp (rlift c n f, rlift c n g)
    | c, n, TPrime e -> TPrime (rlift c n e)
    | c, n, TEnabled a -> TEnabled (rlift c n a)
    | c, n, TSquare (a, v) -> TSquare (rlift c n a, rlift c n v)
    | c, n, TBox f -> TBox (rlift c n f)
    | c, n, TEE f -> TEE (rlift c n f);;

let rec gen_length n x1 = match n, x1 with n, x :: xs -> gen_length (Suc n) xs
                     | n, [] -> n;;

let rec size_list x = gen_length Zero_nat x;;

let insert_formula : tm
  = (let v = TVar (nat_of_num (Bit0 One)) in
     let k = TVar one_nat in
     let s = TVar Zero_nat in
      mk_AA (mk_AA
              (TImp (TBox (TOp (In, [TVar Zero_nat;
                                      TOp
(SetMinus, [TOp (Nats, []); TOp (Enum, [TOp (Num "0", [])])])])),
                      TEE (TAnd (TEq (s, k),
                                  TAnd (TBox
  (TSquare
    (TOp (If, [TEq (s, TOp (Num "0", [])); TEq (TPrime s, TPrime k);
                TAnd (TEq (TPrime v, v),
                       TEq (TPrime s, TOp (Minus, [s; TOp (Num "1", [])])))]),
      TOp (Tuple, [s; v]))),
 TBox (mk_dia_angle (TEq (s, TOp (Num "0", []))) s))))))));;

let rec mk_neq a b = TNot (TEq (a, b));;

let trace_formula : tm
  = (let v = TVar (nat_of_num (Bit0 One)) in
     let h = TVar one_nat in
     let t = TVar Zero_nat in
      mk_AA (TEE (TEE (TAnd (TEq (h, TOp (Num "0", [])),
                              TAnd (TBox (TSquare
   (TAnd (mk_neq (TPrime v) v,
           TAnd (TEq (TPrime h, TOp (Plus, [h; TOp (Num "1", [])])),
                  TEq (TPrime t, t))),
     TOp (Tuple, [h; t; v]))),
                                     TBox (TEq (v, TOp (Apply, [t; h])))))))));;

let rec absent
  c x1 = match c, x1 with c, TVar i -> not (equal_nat i c)
    | c, TRigid i -> true
    | c, TParam (l, k, p) -> less_nat c k
    | c, TBool b -> true
    | c, TOp (s, es) -> list_all (fun b -> b) (map (absent c) es)
    | c, TBind (s, n, ds, e) ->
        list_all (fun b -> b) (map (absent c) ds) && absent c e
    | c, TEq (a, b) -> absent c a && absent c b
    | c, TNot f -> absent c f
    | c, TAnd (f, g) -> absent c f && absent c g
    | c, TOr (f, g) -> absent c f && absent c g
    | c, TImp (f, g) -> absent c f && absent c g
    | c, TPrime e -> absent c e
    | c, TEnabled a -> absent c a
    | c, TSquare (a, v) -> absent c a && absent c v
    | c, TBox f -> absent c f
    | c, TEE f -> si f && absent (Suc c) f;;

let rec unprimed
  c x1 = match c, x1 with c, TVar i -> true
    | c, TRigid i -> true
    | c, TParam (l, k, p) -> equal_param_level l PState || less_nat c k
    | c, TBool b -> true
    | c, TOp (s, es) -> list_all (fun b -> b) (map (unprimed c) es)
    | c, TBind (s, n, ds, e) ->
        list_all (fun b -> b) (map (unprimed c) ds) && unprimed c e
    | c, TEq (a, b) -> unprimed c a && unprimed c b
    | c, TNot f -> unprimed c f
    | c, TAnd (f, g) -> unprimed c f && unprimed c g
    | c, TOr (f, g) -> unprimed c f && unprimed c g
    | c, TImp (f, g) -> unprimed c f && unprimed c g
    | c, TPrime e -> absent c e
    | c, TEnabled a -> true
    | c, TSquare (a, v) -> unprimed c a && absent c v
    | c, TBox f -> absent c f
    | c, TEE f -> si f && absent (Suc c) f;;

let rec fresh_witness
  c x1 a = match c, x1, a with
    c, TVar y, a -> unprimed (if less_nat y c then y else Suc y) a
    | c, TRigid v, a -> false
    | c, TParam (v, va, vb), a -> false
    | c, TBool v, a -> false
    | c, TOp (v, va), a -> false
    | c, TBind (v, va, vb, vc), a -> false
    | c, TEq (v, va), a -> false
    | c, TNot v, a -> false
    | c, TAnd (v, va), a -> false
    | c, TOr (v, va), a -> false
    | c, TImp (v, va), a -> false
    | c, TPrime v, a -> false
    | c, TEnabled v, a -> false
    | c, TSquare (v, va), a -> false
    | c, TBox v, a -> false
    | c, TEE v, a -> false;;

let rec replaceable
  c e x2 = match c, e, x2 with c, e, TVar i -> true
    | c, e, TRigid i -> true
    | c, e, TParam (l, k, p) -> less_nat c k
    | c, e, TBool b -> true
    | c, e, TOp (s, es) -> list_all (fun b -> b) (map (replaceable c e) es)
    | c, e, TBind (s, n, ds, b) ->
        list_all (fun ba -> ba) (map (replaceable c e) ds) &&
          replaceable c (rlift Zero_nat n e) b
    | c, e, TEq (a, b) -> replaceable c e a && replaceable c e b
    | c, e, TNot f -> replaceable c e f
    | c, e, TAnd (f, g) -> replaceable c e f && replaceable c e g
    | c, e, TOr (f, g) -> replaceable c e f && replaceable c e g
    | c, e, TImp (f, g) -> replaceable c e f && replaceable c e g
    | c, e, TPrime a -> replaceable c e a
    | c, e, TEnabled a ->
        replaceable c e a && (unprimed c a || fresh_witness c e a)
    | c, e, TSquare (a, v) -> replaceable c e a && replaceable c e v
    | c, e, TBox f -> replaceable c e f
    | c, e, TEE f -> si f && replaceable (Suc c) (lift Zero_nat e) f;;

let rec allowed
  e f = less_eq_nat (level e) one_nat && replaceable Zero_nat e f;;

let rec minus_nat m n = match m, n with Suc m, Suc n -> minus_nat m n
                    | Zero_nat, n -> Zero_nat
                    | m, Zero_nat -> m;;

let rec replace
  c e x2 = match c, e, x2 with
    c, e, TVar i ->
      (if less_nat i c then TVar i
        else (if equal_nat i c then e else TVar (minus_nat i one_nat)))
    | c, e, TRigid i -> TRigid i
    | c, e, TParam (l, k, p) -> TParam (l, minus_nat k one_nat, p)
    | c, e, TBool b -> TBool b
    | c, e, TOp (s, es) -> TOp (s, map (replace c e) es)
    | c, e, TBind (s, n, ds, b) ->
        TBind (s, n, map (replace c e) ds, replace c (rlift Zero_nat n e) b)
    | c, e, TEq (a, b) -> TEq (replace c e a, replace c e b)
    | c, e, TNot f -> TNot (replace c e f)
    | c, e, TAnd (f, g) -> TAnd (replace c e f, replace c e g)
    | c, e, TOr (f, g) -> TOr (replace c e f, replace c e g)
    | c, e, TImp (f, g) -> TImp (replace c e f, replace c e g)
    | c, e, TPrime a -> TPrime (replace c e a)
    | c, e, TEnabled a -> TEnabled (replace c e a)
    | c, e, TSquare (a, v) -> TSquare (replace c e a, replace c e v)
    | c, e, TBox f -> TBox (replace c e f)
    | c, e, TEE f -> TEE (replace (Suc c) (lift Zero_nat e) f);;

let rec ee_instance
  x0 f = match x0, f with [], f -> Some f
    | e :: es, TEE f ->
        (if allowed e f then ee_instance es (replace Zero_nat e f) else None)
    | e :: es, TVar v -> None
    | e :: es, TRigid v -> None
    | e :: es, TParam (v, va, vb) -> None
    | e :: es, TBool v -> None
    | e :: es, TOp (v, va) -> None
    | e :: es, TBind (v, va, vb, vc) -> None
    | e :: es, TEq (v, va) -> None
    | e :: es, TNot v -> None
    | e :: es, TAnd (v, va) -> None
    | e :: es, TOr (v, va) -> None
    | e :: es, TImp (v, va) -> None
    | e :: es, TPrime v -> None
    | e :: es, TEnabled v -> None
    | e :: es, TSquare (v, va) -> None
    | e :: es, TBox v -> None;;

let rec assumption = function Assumed (u, f) -> [f]
                     | Derived (ps, k, hs, c) -> [];;

let rec assumptions gamma = maps assumption gamma;;

let rec aa_instance
  x0 f = match x0, f with [], f -> Some f
    | e :: es, TNot (TEE (TNot f)) ->
        (if allowed e f then aa_instance es (replace Zero_nat e f) else None)
    | e :: es, TVar v -> None
    | e :: es, TRigid v -> None
    | e :: es, TParam (v, va, vb) -> None
    | e :: es, TBool v -> None
    | e :: es, TOp (v, va) -> None
    | e :: es, TBind (v, va, vb, vc) -> None
    | e :: es, TEq (v, va) -> None
    | e :: es, TNot (TVar va) -> None
    | e :: es, TNot (TRigid va) -> None
    | e :: es, TNot (TParam (va, vb, vc)) -> None
    | e :: es, TNot (TBool va) -> None
    | e :: es, TNot (TOp (va, vb)) -> None
    | e :: es, TNot (TBind (va, vb, vc, vd)) -> None
    | e :: es, TNot (TEq (va, vb)) -> None
    | e :: es, TNot (TNot va) -> None
    | e :: es, TNot (TAnd (va, vb)) -> None
    | e :: es, TNot (TOr (va, vb)) -> None
    | e :: es, TNot (TImp (va, vb)) -> None
    | e :: es, TNot (TPrime va) -> None
    | e :: es, TNot (TEnabled va) -> None
    | e :: es, TNot (TSquare (va, vb)) -> None
    | e :: es, TNot (TBox va) -> None
    | e :: es, TNot (TEE (TVar vb)) -> None
    | e :: es, TNot (TEE (TRigid vb)) -> None
    | e :: es, TNot (TEE (TParam (vb, vc, vd))) -> None
    | e :: es, TNot (TEE (TBool vb)) -> None
    | e :: es, TNot (TEE (TOp (vb, vc))) -> None
    | e :: es, TNot (TEE (TBind (vb, vc, vd, ve))) -> None
    | e :: es, TNot (TEE (TEq (vb, vc))) -> None
    | e :: es, TNot (TEE (TAnd (vb, vc))) -> None
    | e :: es, TNot (TEE (TOr (vb, vc))) -> None
    | e :: es, TNot (TEE (TImp (vb, vc))) -> None
    | e :: es, TNot (TEE (TPrime vb)) -> None
    | e :: es, TNot (TEE (TEnabled vb)) -> None
    | e :: es, TNot (TEE (TSquare (vb, vc))) -> None
    | e :: es, TNot (TEE (TBox vb)) -> None
    | e :: es, TNot (TEE (TEE vb)) -> None
    | e :: es, TAnd (v, va) -> None
    | e :: es, TOr (v, va) -> None
    | e :: es, TImp (v, va) -> None
    | e :: es, TPrime v -> None
    | e :: es, TEnabled v -> None
    | e :: es, TSquare (v, va) -> None
    | e :: es, TBox v -> None
    | e :: es, TEE v -> None;;

let rec context_si
  gamma asa =
    list_all (fun f -> si f && wf Zero_nat f) (asa @ assumptions gamma);;

let rec sum_list _A
  xs = foldr (plus _A.semigroup_add_monoid_add.plus_semigroup_add) xs
         (zero _A.zero_monoid_add);;

let rec plain_fact
  = function Assumed (u, f) -> (if u then conjuncts f else [])
    | Derived (ps, k, hs, c) ->
        (if equal_nat k Zero_nat
          then conjuncts (foldr (fun a b -> TImp (a, b)) (ps @ hs) c) else []);;

let rec closure
  x0 av = match x0, av with Zero_nat, av -> av
    | Suc n, av ->
        (let newa = maps (fire av) av in
          (if null newa then av else closure n (av @ newa)));;

let rec arrows = function TImp (a, c) -> Suc (arrows c)
                 | TAnd (f, g) -> plus_nata (arrows f) (arrows g)
                 | TVar v -> Zero_nat
                 | TRigid v -> Zero_nat
                 | TParam (v, va, vb) -> Zero_nat
                 | TBool v -> Zero_nat
                 | TOp (v, va) -> Zero_nat
                 | TBind (v, va, vb, vc) -> Zero_nat
                 | TEq (v, va) -> Zero_nat
                 | TNot v -> Zero_nat
                 | TOr (v, va) -> Zero_nat
                 | TPrime v -> Zero_nat
                 | TEnabled v -> Zero_nat
                 | TSquare (v, va) -> Zero_nat
                 | TBox v -> Zero_nat
                 | TEE v -> Zero_nat;;

let rec available
  gamma asa =
    (let av = asa @ maps plain_fact gamma in
      closure (sum_list monoid_add_nat (map arrows av)) av);;

let rec readings
  = function
    TImp (f, g) ->
      ([], TImp (f, g)) ::
        map (fun (asa, a) -> (conjuncts f @ asa, a)) (readings g)
    | TNot f -> [([], TNot f); (conjuncts f, TBool false)]
    | TVar v -> [([], TVar v)]
    | TRigid v -> [([], TRigid v)]
    | TParam (v, va, vb) -> [([], TParam (v, va, vb))]
    | TBool v -> [([], TBool v)]
    | TOp (v, va) -> [([], TOp (v, va))]
    | TBind (v, va, vb, vc) -> [([], TBind (v, va, vb, vc))]
    | TEq (v, va) -> [([], TEq (v, va))]
    | TAnd (v, va) -> [([], TAnd (v, va))]
    | TOr (v, va) -> [([], TOr (v, va))]
    | TPrime v -> [([], TPrime v)]
    | TEnabled v -> [([], TEnabled v)]
    | TSquare (v, va) -> [([], TSquare (v, va))]
    | TBox v -> [([], TBox v)]
    | TEE v -> [([], TEE v)];;

let rec sequent
  = function Assumed (u, f) -> []
    | Derived (ps, k, hs, c) ->
        map (fun (asa, g) ->
              (maps conjuncts ps, (k, (maps conjuncts hs @ asa, g))))
          (readings c);;

let rec sequents gamma = maps sequent gamma;;

let rec lifts x0 f = match x0, f with Zero_nat, f -> f
                | Suc k, f -> lift Zero_nat (lifts k f);;

let rec outside
  av k h = list_ex (fun f -> same h (lifts k f) && wf Zero_nat f) av;;

let rec ee_body x0 f = match x0, f with Zero_nat, f -> Some f
                  | Suc k, TEE f -> ee_body k f
                  | Suc k, TVar v -> None
                  | Suc k, TRigid v -> None
                  | Suc k, TParam (v, va, vb) -> None
                  | Suc k, TBool v -> None
                  | Suc k, TOp (v, va) -> None
                  | Suc k, TBind (v, va, vb, vc) -> None
                  | Suc k, TEq (v, va) -> None
                  | Suc k, TNot v -> None
                  | Suc k, TAnd (v, va) -> None
                  | Suc k, TOr (v, va) -> None
                  | Suc k, TImp (v, va) -> None
                  | Suc k, TPrime v -> None
                  | Suc k, TEnabled v -> None
                  | Suc k, TSquare (v, va) -> None
                  | Suc k, TBox v -> None;;

let rec aa_body x0 f = match x0, f with Zero_nat, f -> Some f
                  | Suc k, TNot (TEE (TNot f)) -> aa_body k f
                  | Suc k, TVar v -> None
                  | Suc k, TRigid v -> None
                  | Suc k, TParam (v, va, vb) -> None
                  | Suc k, TBool v -> None
                  | Suc k, TOp (v, va) -> None
                  | Suc k, TBind (v, va, vb, vc) -> None
                  | Suc k, TEq (v, va) -> None
                  | Suc k, TNot (TVar va) -> None
                  | Suc k, TNot (TRigid va) -> None
                  | Suc k, TNot (TParam (va, vb, vc)) -> None
                  | Suc k, TNot (TBool va) -> None
                  | Suc k, TNot (TOp (va, vb)) -> None
                  | Suc k, TNot (TBind (va, vb, vc, vd)) -> None
                  | Suc k, TNot (TEq (va, vb)) -> None
                  | Suc k, TNot (TNot va) -> None
                  | Suc k, TNot (TAnd (va, vb)) -> None
                  | Suc k, TNot (TOr (va, vb)) -> None
                  | Suc k, TNot (TImp (va, vb)) -> None
                  | Suc k, TNot (TPrime va) -> None
                  | Suc k, TNot (TEnabled va) -> None
                  | Suc k, TNot (TSquare (va, vb)) -> None
                  | Suc k, TNot (TBox va) -> None
                  | Suc k, TNot (TEE (TVar vb)) -> None
                  | Suc k, TNot (TEE (TRigid vb)) -> None
                  | Suc k, TNot (TEE (TParam (vb, vc, vd))) -> None
                  | Suc k, TNot (TEE (TBool vb)) -> None
                  | Suc k, TNot (TEE (TOp (vb, vc))) -> None
                  | Suc k, TNot (TEE (TBind (vb, vc, vd, ve))) -> None
                  | Suc k, TNot (TEE (TEq (vb, vc))) -> None
                  | Suc k, TNot (TEE (TAnd (vb, vc))) -> None
                  | Suc k, TNot (TEE (TOr (vb, vc))) -> None
                  | Suc k, TNot (TEE (TImp (vb, vc))) -> None
                  | Suc k, TNot (TEE (TPrime vb)) -> None
                  | Suc k, TNot (TEE (TEnabled vb)) -> None
                  | Suc k, TNot (TEE (TSquare (vb, vc))) -> None
                  | Suc k, TNot (TEE (TBox vb)) -> None
                  | Suc k, TNot (TEE (TEE vb)) -> None
                  | Suc k, TAnd (v, va) -> None
                  | Suc k, TOr (v, va) -> None
                  | Suc k, TImp (v, va) -> None
                  | Suc k, TPrime v -> None
                  | Suc k, TEnabled v -> None
                  | Suc k, TSquare (v, va) -> None
                  | Suc k, TBox v -> None
                  | Suc k, TEE v -> None;;

let rec join_and
  x0 h = match x0, h with TAnd (f, g), h -> TAnd (f, join_and g h)
    | TVar v, h -> TAnd (TVar v, h)
    | TRigid v, h -> TAnd (TRigid v, h)
    | TParam (v, va, vb), h -> TAnd (TParam (v, va, vb), h)
    | TBool v, h -> TAnd (TBool v, h)
    | TOp (v, va), h -> TAnd (TOp (v, va), h)
    | TBind (v, va, vb, vc), h -> TAnd (TBind (v, va, vb, vc), h)
    | TEq (v, va), h -> TAnd (TEq (v, va), h)
    | TNot v, h -> TAnd (TNot v, h)
    | TOr (v, va), h -> TAnd (TOr (v, va), h)
    | TImp (v, va), h -> TAnd (TImp (v, va), h)
    | TPrime v, h -> TAnd (TPrime v, h)
    | TEnabled v, h -> TAnd (TEnabled v, h)
    | TSquare (v, va), h -> TAnd (TSquare (v, va), h)
    | TBox v, h -> TAnd (TBox v, h)
    | TEE v, h -> TAnd (TEE v, h);;

let rec join_or x0 h = match x0, h with TOr (f, g), h -> TOr (f, join_or g h)
                  | TVar v, h -> TOr (TVar v, h)
                  | TRigid v, h -> TOr (TRigid v, h)
                  | TParam (v, va, vb), h -> TOr (TParam (v, va, vb), h)
                  | TBool v, h -> TOr (TBool v, h)
                  | TOp (v, va), h -> TOr (TOp (v, va), h)
                  | TBind (v, va, vb, vc), h -> TOr (TBind (v, va, vb, vc), h)
                  | TEq (v, va), h -> TOr (TEq (v, va), h)
                  | TNot v, h -> TOr (TNot v, h)
                  | TAnd (v, va), h -> TOr (TAnd (v, va), h)
                  | TImp (v, va), h -> TOr (TImp (v, va), h)
                  | TPrime v, h -> TOr (TPrime v, h)
                  | TEnabled v, h -> TOr (TEnabled v, h)
                  | TSquare (v, va), h -> TOr (TSquare (v, va), h)
                  | TBox v, h -> TOr (TBox v, h)
                  | TEE v, h -> TOr (TEE v, h);;

let rec regroup
  = function TVar i -> TVar i
    | TRigid i -> TRigid i
    | TParam (l, k, p) -> TParam (l, k, p)
    | TBool b -> TBool b
    | TOp (s, es) -> TOp (s, map regroup es)
    | TBind (s, n, ds, e) -> TBind (s, n, map regroup ds, regroup e)
    | TEq (a, b) -> TEq (regroup a, regroup b)
    | TNot f -> TNot (regroup f)
    | TAnd (f, g) -> join_and (regroup f) (regroup g)
    | TOr (f, g) -> join_or (regroup f) (regroup g)
    | TImp (f, g) -> TImp (regroup f, regroup g)
    | TPrime e -> TPrime (regroup e)
    | TEnabled a -> TEnabled (regroup a)
    | TSquare (a, v) -> TSquare (regroup a, regroup v)
    | TBox f -> TBox (regroup f)
    | TEE f -> TEE (regroup f);;

let rec all_interval_nat
  p i j = less_eq_nat j i || p i && all_interval_nat p (Suc i) j;;

let rec names
  es h =
    not (all_interval_nat
          (comp not
            (fun i ->
              same h
                (TBox (TEq (TVar (minus_nat (size_list es) (Suc i)),
                             lifts (size_list es) (nth es i))))))
          Zero_nat (size_list es));;

let rec check_reading
  x0 gamma x2 = match x0, gamma, x2 with
    EEIntro es, gamma, (asa, g) ->
      wf Zero_nat g &&
        (match ee_instance es g with None -> false
          | Some f ->
            (let av = map regroup (available gamma asa) in
              list_all (fun c -> among c av) (conjuncts (regroup f))))
    | EEIntroFrom es, gamma, (asa, g) ->
        wf Zero_nat g &&
          (match ee_body (size_list es) g with None -> false
            | Some f ->
              list_all (fun e -> less_eq_nat (level e) one_nat) es &&
                (list_all (wf Zero_nat) (assumptions gamma) &&
                  (let av = available gamma asa in
                    list_ex
                      (fun (fs, fa) ->
                        list_ex
                          (fun (ps, (k, (hs, c))) ->
                            equal_nat k (size_list es) &&
                              (same c fa &&
                                (list_all (fun p -> among p av) ps &&
                                  list_all
                                    (fun h ->
                                      among h fs ||
(names es h || outside av k h))
                                    hs)))
                          (sequents gamma))
                      (readings f))))
    | EEElim, gamma, (asa, g) ->
        si g &&
          (wf Zero_nat g &&
            (context_si gamma asa &&
              (let av = available gamma asa in
                list_ex
                  (fun (ps, (k, (hs, c))) ->
                    same c (lifts k g) &&
                      (list_all (fun p -> among p av) ps &&
                        list_ex
                          (fun a ->
                            (match ee_body k a with None -> false
                              | Some f ->
                                wf Zero_nat a &&
                                  (let fs = conjuncts f in
                                    list_all
                                      (fun h -> among h fs || outside av k h)
                                      hs)))
                          av))
                  (sequents gamma))))
    | AAIntro, gamma, (asa, g) ->
        wf Zero_nat g &&
          (context_si gamma asa &&
            (let av = available gamma asa in
              list_ex
                (fun (ps, (k, (hs, c))) ->
                  list_all (fun p -> among p av) ps &&
                    (match aa_body k g with None -> false
                      | Some f ->
                        list_ex
                          (fun (fs, fa) ->
                            same c fa &&
                              list_all (fun h -> among h fs || outside av k h)
                                hs)
                          (readings f)))
                (sequents gamma)))
    | AAElim es, gamma, (asa, g) ->
        list_ex
          (fun a ->
            (match aa_instance es a with None -> false
              | Some f -> wf Zero_nat a && same (regroup f) (regroup g)))
          (available gamma asa)
    | TraceAxiom, gamma, (asa, g) -> same g trace_formula
    | InsertAxiom, gamma, (asa, g) -> same g insert_formula;;

let rec check
  r (Obligation (gamma, g)) = list_ex (check_reading r gamma) (readings g);;

end;; (*struct Ee_checker*)
