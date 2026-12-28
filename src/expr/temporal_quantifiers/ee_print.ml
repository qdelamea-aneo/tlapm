(* Terms of the verified checker, printed in TLA+. See the interface. *)
open Property
open E_t
open Ee_checker.Ee_checker

module B = Builtin
module Symbol = Ee_translate.Symbol
let int = Ee_search.int

let hint s : Util.hint = noprops s
let mk (e : expr_) : expr = noprops e

(* The wrappers of an instance (see `E_wrapper`) as \E xs : ENABLED A *)
let without_wrappers = object (self)
  inherit [unit] E_visit.map as super
  method expr scx e =
    match E_wrapper.of_expr e with
    | Some w when w.shifted -> self#expr scx (E_wrapper.to_operator w e)
    | _ -> super#expr scx e
end

let expr (cx : ctx) (e : expr) : string =
  try
    let e = without_wrappers#expr ((), cx) e in
    let s = Format.asprintf "@[<hov2>%a@]"
        (E_fmt.pp_print_expr (cx, Ctx.dot)) e in
    if String.length s > 1500 then String.sub s 0 1500 ^ " ..." else s
  with
  | (Util.Internal_timeout | Stack_overflow | Out_of_memory) as e -> raise e
  | _ -> "<formula that cannot be printed>"


(* The names of the binders are found by their bodies, whatever the free
   identifiers of these: they change when a term is moved. *)
module Table = Hashtbl.Make (struct
  type t = tm
  let equal = ( = )
  let hash = Hashtbl.hash_param 100 200
end)

let rec close d r (e : tm) : tm =
  let f = close d r in
  match e with
  | TVar i -> if int i < d then e else TBool true
  | TRigid i -> if int i < r then e else TBool true
  | TParam (l, _, p) -> TParam (l, Zero_nat, p)
  | TBool _ -> e
  | TOp (s, es) -> TOp (s, List.map f es)
  | TBind (s, n, ds, b) -> TBind (s, n, List.map f ds, close d (r + int n) b)
  | TEq (a, b) -> TEq (f a, f b)
  | TNot a -> TNot (f a)
  | TAnd (a, b) -> TAnd (f a, f b)
  | TOr (a, b) -> TOr (f a, f b)
  | TImp (a, b) -> TImp (f a, f b)
  | TPrime a -> TPrime (f a)
  | TEnabled a -> TEnabled (f a)
  | TSquare (a, v) -> TSquare (f a, f v)
  | TBox a -> TBox (f a)
  | TEE a -> TEE (close (d + 1) r a)

type t = {
  context : E_t.hyp array ;
  variables : int array ;  (* positions of the variables, innermost first *)
  names : Util.hint list Table.t Lazy.t ;
}

(* The declarations of the context. If several have the same name, a comment
   says where each one is: a module can extend two modules that both declare
   it. *)
let declarations (cx : E_t.hyp array) : E_t.hyp array =
  let is_declaration h = match h.core with Fresh _ | Flex _ -> true | _ -> false in
  let count = Hashtbl.create 100 in
  let number h = Option.value ~default:0 (Hashtbl.find_opt count (hyp_name h)) in
  Array.iter (fun h ->
    if is_declaration h then Hashtbl.replace count (hyp_name h) (number h + 1)) cx;
  let rename h (x : Util.hint) : Util.hint =
    match Util.query_locus x, Util.query_locus h with
    | Some l, _ | None, Some l when l.start <> Loc.dummy ->
        (x.core ^ Printf.sprintf "(*%s, line %d*)" (Filename.basename l.file) (Loc.line l.start)) @@ x
    | _ -> x in
  Array.map (fun h ->
    if not (is_declaration h) || number h < 2 then h else
    match h.core with
    | Fresh (x, shape, kind, domain) -> Fresh (rename h x, shape, kind, domain) @@ h
    | Flex x -> Flex (rename h x) @@ h
    | _ -> h) cx

let make (v : Ee_translate.t) : t =
  let variables = ref [] in
  Array.iteri begin fun p h ->
    match h.core with Flex _ -> variables := p :: !variables | _ -> ()
  end v.context;
  let names = lazy begin
    let table = Table.create 100 in
    List.iter begin fun (xs, body) ->
      Table.replace table (close 1 0 body) xs;
      Table.replace table (close 0 (List.length xs) body) xs
    end v.names;
    table
  end in
  { context = declarations v.context ; variables = Array.of_list !variables ; names }

(* names for the [n] rigid identifiers, or for the variable if [n] = 0, that
   are bound in [body] *)
let binder_names pr n body : Util.hint list =
  match Table.find_opt (Lazy.force pr.names)
          (if n = 0 then close 1 0 body else close 0 n body) with
  | Some xs when List.length xs = max n 1 -> xs
  | _ -> List.init (max n 1) (fun i ->
      hint (if i = 0 then "x" else "x" ^ string_of_int i))

let name pr p = hyp_name pr.context.(p)


(****************************************************************************)
(* From terms to expressions                                                *)
(****************************************************************************)

let apply b es = mk (Apply (mk (Internal b), es))

(* the symbol of a constant operator, from its name *)
let parse (s : string) : Symbol.t option =
  let scan format f = try Some (Scanf.sscanf s format f) with _ -> None in
  let domains f rest =
    Some (f (List.init (String.length rest) (fun i -> rest.[i] = 'D'))) in
  let rec labels s = match Scanf.sscanf s " %S%n" (fun l n -> (l, n)) with
    | (l, n) -> l :: labels (String.sub s n (String.length s - n))
    | exception _ -> [] in
  let point s =
    let rec go i =
      if i >= String.length s then [] else
      if s.[i] = '[' then Symbol.Index :: go (i + 2)
      else
        let rest = String.sub s i (String.length s - i) in
        Scanf.sscanf rest "%S%n" (fun l n -> Symbol.Label l :: go (i + n)) in
    go 0 in
  let (kind, rest) = match String.index_opt s ' ' with
    | None -> (s, "")
    | Some i -> (String.sub s 0 i, String.sub s (i + 1) (String.length s - i - 1))
  in
  match kind with
  | "constant" -> scan "constant %d %S" (fun p x -> Symbol.Declared (p, x))
  | "string" -> scan "string %S" (fun s -> Symbol.String s)
  | "decimal" -> scan "decimal %S %S" (fun m n -> Symbol.Decimal (m, n))
  | "builtin" ->
      List.find_opt (fun b -> B.builtin_to_string b = rest)
        B.[ STRING ; BOOLEAN ; Int ; Real ; Infinity ; SUBSET ; UNION ;
            DOMAIN ; Uminus ; Seq ; Len ; Head ; Tail ; Equiv ; Subseteq ;
            Notmem ; Cap ; Cup ; Times ; Ratio ; Quotient ; Remainder ; Exp ;
            Lteq ; Lt ; Gteq ; Gt ; Divides ; Range ; BSeq ; Cat ; Append ;
            SelectSeq ; SubSeq ]
      |> Option.map (fun b -> Symbol.Builtin b)
  | "product" -> Some Product
  | "arrow" -> Some Arrow
  | "records" -> Some (Records (labels rest))
  | "record" -> Some (Record (labels rest))
  | "field" -> scan "field %S" (fun l -> Symbol.Field l)
  | "except" ->
      (try Some (Except (List.map point (String.split_on_char ',' rest)))
       with _ -> None)
  | "case" -> scan "case %d %B" (fun n o -> Symbol.Case (n, o))
  | "forall" -> domains (fun ds -> Symbol.Forall ds) rest
  | "exists" -> domains (fun ds -> Symbol.Exists ds) rest
  | "choose" -> domains (fun ds -> Symbol.Choose ds) rest
  | "subset" -> Some Subset
  | "image" -> domains (fun ds -> Symbol.Image ds) rest
  | "function" -> domains (fun ds -> Symbol.Function ds) rest
  | _ -> None

type local = V | R

(* [locals]: the binders around the term, innermost first *)
let rec expression pr (locals : local list) (t : tm) : expr =
  let ex = expression pr locals in
  let position p =
    Ix (List.length locals + Array.length pr.context - p) in
  let index kind i =
    let rec go n i = function
      | k :: ks when k = kind -> if i = 0 then Ix n else go (n + 1) (i - 1) ks
      | _ :: ks -> go (n + 1) i ks
      | [] when kind = V && i < Array.length pr.variables ->
          position pr.variables.(i)
      | [] -> Opaque "?"
    in
    mk (go 1 i locals) in
  let rec conjuncts = function
    | TAnd (a, b) -> conjuncts a @ conjuncts b | a -> [ex a] in
  let rec disjuncts = function
    | TOr (a, b) -> disjuncts a @ disjuncts b | a -> [ex a] in
  match t with
  | TVar i -> index V (int i)
  | TRigid i -> index R (int i)
  | TParam (_, _, p) -> mk (position (int p))
  | TBool b -> mk (Internal (if b then B.TRUE else B.FALSE))
  | TOp (Num m, []) -> mk (Num (m, ""))
  | TOp (Nats, []) -> mk (Internal B.Nat)
  | TOp (Plus, es) -> apply B.Plus (List.map ex es)
  | TOp (Minus, es) -> apply B.Minus (List.map ex es)
  | TOp (In, es) -> apply B.Mem (List.map ex es)
  | TOp (SetMinus, es) -> apply B.Setminus (List.map ex es)
  | TOp (Enum, es) -> mk (SetEnum (List.map ex es))
  | TOp (Tuple, es) -> mk (Tuple (List.map ex es))
  | TOp (Apply, f :: es) -> mk (FcnApp (ex f, List.map ex es))
  | TOp (If, [a ; b ; c]) -> mk (If (ex a, ex b, ex c))
  | TOp (Name s, es) ->
      mk (operator pr (parse s) s (List.map ex es) position)
  | TOp _ -> mk (Opaque "?")
  | TBind (Name s, n, ds, b) ->
      let n = int n in
      let xs = binder_names pr n b in
      let body = expression pr (List.init n (fun _ -> R) @ locals) b in
      mk (quantifier (parse s) xs (List.map ex ds) body)
  | TBind _ -> mk (Opaque "?")
  | TEq (a, b) -> apply B.Eq [ex a ; ex b]
  | TNot (TEq (a, b)) -> apply B.Neq [ex a ; ex b]
  | TNot (TBox (TSquare (TNot a, v))) -> mk (Tsub (Dia, ex a, ex v))
  | TNot (TBox (TNot a)) -> apply B.Diamond [ex a]
  | TNot (TEE (TNot b)) ->
      let rec go locals = function
        | TNot (TEE (TNot b)) ->
            let (xs, e) = go (V :: locals) b in
            (binder_names pr 0 b @ xs, e)
        | b -> ([], expression pr locals b) in
      let (xs, e) = go (V :: locals) b in
      mk (Tquant (Forall, binder_names pr 0 b @ xs, e))
  | TEE b ->
      let rec go locals = function
        | TEE b ->
            let (xs, e) = go (V :: locals) b in
            (binder_names pr 0 b @ xs, e)
        | b -> ([], expression pr locals b) in
      let (xs, e) = go (V :: locals) b in
      mk (Tquant (Exists, binder_names pr 0 b @ xs, e))
  | TNot a -> apply B.Neg [ex a]
  | TAnd _ -> mk (List (And, conjuncts t))
  | TOr (TBox (TNot (TBox (TSquare (TNot a, v)))), _) when t = mk_WF v a ->
      mk (Fair (Weak, ex v, ex a))
  | TOr (TBox (TNot (TBox (TSquare (TNot a, v)))), _) when t = mk_SF v a ->
      mk (Fair (Strong, ex v, ex a))
  | TOr _ -> mk (List (Or, disjuncts t))
  | TImp (a, b) -> apply B.Implies [ex a ; ex b]
  | TPrime a -> apply B.Prime [ex a]
  | TEnabled a -> apply B.ENABLED [ex a]
  | TSquare (a, v) -> mk (Sub (Box, ex a, ex v))
  | TBox (TSquare (a, v)) -> mk (Tsub (Box, ex a, ex v))
  | TBox a -> apply (B.Box true) [ex a]

and operator _pr (s : Symbol.t option) text es position : expr_ =
  let app e : expr_ = if es = [] then e else Apply (mk e, es) in
  let rec pairs = function
    | a :: b :: rest -> let (ps, last) = pairs rest in ((a, b) :: ps, last)
    | rest -> ([], rest) in
  match s, es with
  | Some (Declared (p, _)), _ -> app (position p)
  | Some (String s), [] -> String s
  | Some (Decimal (m, n)), [] -> Num (m, n)
  | Some (Builtin b), _ -> app (Internal b)
  | Some Product, _ -> Product es
  | Some Arrow, [a ; b] -> Arrow (a, b)
  | Some (Records ls), _ when List.length ls = List.length es ->
      Rect (List.combine ls es)
  | Some (Record ls), _ when List.length ls = List.length es ->
      Record (List.combine ls es)
  | Some (Field l), [f] -> Dot (f, l)
  | Some (Case (_, other)), _ ->
      begin match pairs es with
        | (arms, [o]) when other -> Case (arms, Some o)
        | (arms, _) -> Case (arms, None)
      end
  | Some (Except us), f :: es ->
      let next = ref es in
      let take () = match !next with
        | e :: es -> next := es; e
        | [] -> mk (Opaque "?") in
      let update ps =
        let ps = List.map (function
          | Symbol.Label l -> Except_dot l
          | Symbol.Index -> Except_apply (take ())) ps in
        let value = take () in
        (ps, value) in
      Except (f, List.map update us)
  | _ -> app (Opaque text)

and quantifier (s : Symbol.t option) xs ds body : expr_ =
  let bounds shape =
    let ds = ref ds in
    List.map2 begin fun x has_domain ->
      match has_domain, !ds with
      | true, d :: rest -> ds := rest; (x, Constant, Domain d)
      | _ -> (x, Constant, No_domain)
    end xs shape in
  match s, xs, ds with
  | Some (Forall shape), _, _ -> Quant (Forall, bounds shape, body)
  | Some (Exists shape), _, _ -> Quant (Exists, bounds shape, body)
  | Some (Choose [false]), [x], [] -> Choose (x, None, body)
  | Some (Choose [true]), [x], [d] -> Choose (x, Some d, body)
  | Some Subset, [x], [d] -> SetSt (x, d, body)
  | Some (Image shape), _, _ -> SetOf (body, bounds shape)
  | Some (Function shape), _, _ -> Fcn (bounds shape, body)
  | _ -> Opaque "?"


let term pr ?(xs = []) (t : tm) : string =
  let cx = Deque.of_list (Array.to_list pr.context) in
  let cx = Deque.append_list cx (List.map (fun x -> Flex x @@ x) xs) in
  match expression pr (List.map (fun _ -> V) xs) t with
  | e -> expr cx e
  | exception ((Util.Internal_timeout | Stack_overflow | Out_of_memory) as e) ->
      raise e
  | exception _ -> "<formula that cannot be printed>"

let rec bound pr n (g : tm) : Util.hint list =
  match g with
  | (TNot (TEE (TNot b)) | TEE b) when n > 0 ->
      binder_names pr 0 b @ bound pr (n - 1) b
  | _ -> List.init n (fun _ -> hint "x")

let before pr p = Deque.of_list (Array.to_list (Array.sub pr.context 0 p))

let hypothesis pr p : string =
  match pr.context.(p).core with
  | Fact (e, _, _) | Fresh (_, _, _, Bounded (e, _)) -> expr (before pr p) e
  | _ -> name pr p

let is_sequent pr p : bool =
  let rec go p (e : E_t.expr) = match e.core with
    | Sequent _ -> true
    | Parens (e, _) -> go p e
    | Ix n when n <= p ->
        begin match pr.context.(p - n).core with
          | Defn ({core = Operator (_, e)}, _, _, _) -> go (p - n) e
          | _ -> false
        end
    | _ -> false in
  match pr.context.(p).core with
  | Fact (e, _, _) -> go p e
  | _ -> false
