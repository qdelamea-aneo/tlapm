(* The translation of a proof obligation for the verified checker.
   TRUSTED: see the interface for what it must do. *)
open Property
open E_t

module B = Builtin
module C = Ee_checker.Ee_checker


exception Refuse of string
exception Too_large

let refuse fmt = Printf.ksprintf (fun s -> raise (Refuse s)) fmt

(* The number of nodes that may be visited: the size of a formula can be
   exponential in the size of the definitions. *)
let max_nodes = 3_000_000

let rec nat n = if n <= 0 then C.Zero_nat else C.Suc (nat (n - 1))


(****************************************************************************)
(* Symbols                                                                  *)
(****************************************************************************)

module Symbol = struct
  type point = Label of string | Index

  type t =
    | Declared of int * string
    | String of string
    | Decimal of string * string
    | Builtin of B.builtin
    | Product
    | Arrow
    | Records of string list
    | Record of string list
    | Field of string
    | Except of point list list
    | Case of int * bool
    | Forall of bool list
    | Exists of bool list
    | Choose of bool list
    | Subset
    | Image of bool list
    | Function of bool list

  (* `%S` puts a string between quotes, and escapes quotes and characters
     that are not ASCII: so the parts of a name cannot be confused. *)
  let name (s : t) : string =
    let p = Printf.sprintf in
    let labels ls = String.concat " " (List.map (p "%S") ls) in
    let point = function Label l -> p "%S" l | Index -> "[]" in
    let points ps = String.concat "" (List.map point ps) in
    let domains ds =
      String.concat "" (List.map (fun d -> if d then "D" else "N") ds) in
    match s with
    | Declared (i, x) -> p "constant %d %S" i x
    | String s -> p "string %S" s
    | Decimal (m, n) -> p "decimal %S %S" m n
    | Builtin b -> p "builtin %s" (B.builtin_to_string b)
    | Product -> "product"
    | Arrow -> "arrow"
    | Records ls -> p "records %s" (labels ls)
    | Record ls -> p "record %s" (labels ls)
    | Field l -> p "field %S" l
    | Except us -> p "except %s" (String.concat "," (List.map points us))
    | Case (n, other) -> p "case %d %b" n other
    | Forall ds -> p "forall %s" (domains ds)
    | Exists ds -> p "exists %s" (domains ds)
    | Choose ds -> p "choose %s" (domains ds)
    | Subset -> "subset"
    | Image ds -> p "image %s" (domains ds)
    | Function ds -> p "function %s" (domains ds)
end

let symbol s es = C.TOp (C.Name (Symbol.name s), es)
let binder s ds n body = C.TBind (C.Name (Symbol.name s), nat n, ds, body)


(****************************************************************************)
(* Scopes                                                                   *)
(****************************************************************************)

(* What an identifier stands for. Variables and rigid identifiers are known
   by the number of those that are declared before them. *)
type meaning =
  | Variable of int
  | Rigid of int
  | Constant of Symbol.t * int  (* a declared constant; number of arguments *)
  | Parameter of C.param_level * int  (* position in the context *)
  | Expression of scope * expr  (* a definition or an argument *)
  | Unusable of string  (* why *)

and scope = {
  context : meaning array ;  (* the hypotheses of the obligation *)
  size : int ;  (* only the first [size] hypotheses are visible *)
  locals : meaning list ;  (* innermost first *)
  variables : int ;  (* number of variables, with those of the context *)
  rigids : int ;
}

(* What is counted while an obligation is translated. *)
type run = {
  declared : int ;  (* number of variables of the context *)
  mutable nodes : int ;
  mutable names : (Util.hint list * C.tm) list ;
}

let visit run =
  run.nodes <- run.nodes + 1;
  if run.nodes > max_nodes then raise Too_large

let identifier (sc : scope) (n : int) : meaning =
  let k = List.length sc.locals in
  if n >= 1 && n <= k then List.nth sc.locals (n - 1)
  else if n > k && n - k <= sc.size then sc.context.(sc.size - (n - k))
  else refuse "internal error: index out of bounds"

let push (sc : scope) (m : meaning) = { sc with locals = m :: sc.locals }

let push_variable sc =
  { (push sc (Variable sc.variables)) with variables = sc.variables + 1 }

let push_rigid sc =
  { (push sc (Rigid sc.rigids)) with rigids = sc.rigids + 1 }

let rec times n f x = if n = 0 then x else times (n - 1) f (f x)

let fact = Unusable "internal error: reference to a fact"


(* [head run sc e]: the expression [e], in the scope [sc], with definitions
   expanded and operators applied until neither is possible at its root. The
   result has the same meaning: an expression that comes from another scope
   is used in that scope, where the variables bound since are not visible. *)
let rec head (run : run) (sc : scope) (e : expr) : scope * expr =
  visit run;
  match e.core with
  | Parens (e, _) | With (e, _) | Apply (e, []) -> head run sc e
  | Let (ds, b) -> head run (List.fold_left (fun sc d -> push sc (local sc d)) sc ds) b
  | Ix n ->
      begin match identifier sc n with
        | Expression (sc', e) ->
            head run
              { sc' with variables = sc.variables ; rigids = sc.rigids } e
        | Variable _ | Rigid _ | Constant _ | Parameter _ | Unusable _ ->
            (sc, e)
      end
  | Apply (op, args) ->
      begin match head run sc op with
        | (sc', {core = Lambda (params, body)}) ->
            if List.length params <> List.length args then
              refuse "an operator is applied to the wrong number of arguments";
            head run (List.fold_left
              (fun sc' a -> push sc' (Expression (sc, a))) sc' args) body
        | _ -> (sc, e)
      end
  | _ -> (sc, e)

and local (sc : scope) (d : defn) : meaning =
  match d.core with
  | Operator (_, e) | Bpragma (_, e, _) -> Expression (sc, e)
  | Recursive (x, _) ->
      Unusable ("the recursive operator " ^ x.core ^ " cannot be unfolded")
  | Instance (x, _) ->
      Unusable ("the instance " ^ x.core ^ " cannot be unfolded")


(****************************************************************************)
(* Expressions                                                              *)
(****************************************************************************)

(* Conjunctions and disjunctions are nested to the right. They are
   associative, also for operands that are not Boolean. *)
let rec conj a b =
  match a with C.TAnd (a1, a2) -> C.TAnd (a1, conj a2 b) | _ -> C.TAnd (a, b)

let rec disj a b =
  match a with C.TOr (a1, a2) -> C.TOr (a1, disj a2 b) | _ -> C.TOr (a, b)

let rec junction op empty = function
  | [] -> empty
  | [e] -> e
  | e :: es -> op e (junction op empty es)

(* <>F; and <>(A /\ v' # v) as <><<A>>_v, that is ~[][~A]_v *)
let diamond = function
  | C.TAnd (a, C.TNot (C.TEq (C.TPrime v, w))) when v = w -> C.mk_dia_angle a v
  | f -> C.mk_dia f

(* The syntax of the checker gives a value to expressions that are not
   level-correct; they are not expressions of TLA+. *)
let at_most n what (e : C.tm) : C.tm =
  let rec le n k = match k with
    | C.Zero_nat -> true
    | C.Suc k -> n > 0 && le (n - 1) k in
  if le n (C.level e) then e
  else refuse "%s (it is %s)" what
    (if le 1 (C.level e) then "a state function"
     else if le 2 (C.level e) then "an action"
     else "a temporal formula")

let action what = at_most 2 (what ^ " is not an action")
let state_function what = at_most 1 (what ^ " is not a state function")

let square a v =
  C.TSquare (action "A in [A]_v" a, state_function "v in [A]_v" v)
let angle_parts a v =
  (action "A in <<A>>_v" a, state_function "v in <<A>>_v" v)
let fair_parts a v =
  (action "the action of WF or SF" a,
   state_function "the subscript of WF or SF" v)
let prime e = C.TPrime (state_function "the expression under a prime" e)
let enabled a = C.TEnabled (action "the argument of ENABLED" a)


(* The builtin operator [b] applied to [es]. *)
let builtin (b : B.builtin) (es : C.tm list) : C.tm =
  let wrong k =
    refuse "the builtin operator %s is applied to %d argument(s) instead of %d"
      (B.builtin_to_string b) (List.length es) k in
  let constant e = match es with [] -> e | _ -> wrong 0 in
  let unary f = match es with [x] -> f x | _ -> wrong 1 in
  let binary f = match es with [x ; y] -> f x y | _ -> wrong 2 in
  let uninterpreted k =
    if List.length es = k then symbol (Builtin b) es else wrong k in
  let unsupported () =
    let name = match b with
      | Actplus -> "-+->"
      | _ -> B.builtin_to_string b in
    refuse "the operator %s is not supported" name in
  match b with
  | TRUE -> constant (C.TBool true)
  | FALSE -> constant (C.TBool false)
  | Nat -> constant (C.TOp (C.Nats, []))
  | STRING | BOOLEAN | Int | Real | Infinity -> uninterpreted 0
  | Neg -> unary (fun x -> C.TNot x)
  | Conj -> binary conj
  | Disj -> binary disj
  | Implies -> binary (fun x y -> C.TImp (x, y))
  | Eq -> binary (fun x y -> C.TEq (x, y))
  | Neq -> binary C.mk_neq
  | Plus -> binary (fun x y -> C.TOp (C.Plus, [x ; y]))
  | Minus -> binary (fun x y -> C.TOp (C.Minus, [x ; y]))
  | Mem -> binary (fun x y -> C.TOp (C.In, [x ; y]))
  | Setminus -> binary (fun x y -> C.TOp (C.SetMinus, [x ; y]))
  | SUBSET | UNION | DOMAIN | Uminus | Seq | Len | Head | Tail ->
      uninterpreted 1
  | Equiv | Subseteq | Notmem | Cap | Cup | Times | Ratio | Quotient
  | Remainder | Exp | Lteq | Lt | Gteq | Gt | Divides | Range | BSeq | Cat
  | Append | SelectSeq -> uninterpreted 2
  | SubSeq -> uninterpreted 3
  | Prime -> unary prime
  | UNCHANGED -> unary (fun x -> C.TEq (prime x, x))
  | ENABLED -> unary enabled
  | Box true -> unary (fun x -> C.TBox x)
  | Diamond -> unary diamond
  | Leadsto -> binary (fun x y -> C.TBox (C.TImp (x, diamond y)))
  | Unprimable ->
      (* The value of the argument in the current state, also under a prime.
         A WITNESS step puts this mark on its witness. *)
      unary (at_most 0 "it contains a term introduced by a WITNESS step that \
                        is not a constant (tlapm marks this term, and the \
                        mark is not printed); state the instance as a step \
                        instead of using WITNESS")
  | Cdot -> refuse "it contains a composition of actions (\\cdot), which the \
                    rules for temporal quantifiers do not support"
  | StrongPrime | Actplus | Box false | Irregular
  | OneArg | Extend | Print | PrintT | Assert | JavaTime | TLCGet | TLCSet
  | Permutations | SortSeq | RandomElement | Any | ToString -> unsupported ()


(* [term run sc e]: the expression [e] of the scope [sc]. *)
let rec term (run : run) (sc : scope) (e : expr) : C.tm =
  let (sc, e) = head run sc e in
  let tm = term run sc in
  let bind n b hints =
    let b = term run (times n push_rigid sc) b in
    run.names <- (hints, b) :: run.names; b in
  let tuply () = refuse "tuple declarations are not supported" in
  match e.core with
  | Ix n -> declared run sc (identifier sc n) []
  | Apply (op, args) ->
      begin match head run sc op with
        | (_, {core = Internal b}) -> builtin b (List.map tm args)
        | (sc', {core = Ix n}) ->
            declared run sc (identifier sc' n) (List.map tm args)
        | (_, {core = Opaque _}) -> wrapper run sc e
        | _ -> refuse "an expression that is not an operator is applied to \
                       arguments"
      end
  | Internal b -> builtin b []
  | String s -> symbol (String s) []
  | Num (m, "") -> C.TOp (C.Num m, [])
  | Num (m, n) -> symbol (Decimal (m, n)) []
  | If (p, a, b) -> C.TOp (C.If, [tm p ; tm a ; tm b])
  | List ((And | Refs), es) ->
      junction conj (C.TBool true) (List.map tm es)
  | List (Or, es) -> junction disj (C.TBool false) (List.map tm es)
  | Case (arms, other) ->
      symbol (Case (List.length arms, other <> None))
        (List.concat_map (fun (p, a) -> [tm p ; tm a]) arms
         @ List.map tm (Option.to_list other))
  | Quant (q, bs, b) ->
      let (shape, ds) = bounds run sc bs in
      binder (match q with Forall -> Forall shape | Exists -> Exists shape)
        ds (List.length bs) (bind (List.length bs) b (hints bs))
  | Tquant (q, xs, b) ->
      let body = term run (times (List.length xs) push_variable sc) b in
      List.fold_right begin fun x body ->
        run.names <- ([x], body) :: run.names;
        match q with Exists -> C.TEE body | Forall -> C.mk_AA body
      end xs body
  | Choose (x, None, b) -> binder (Choose [false]) [] 1 (bind 1 b [x])
  | Choose (x, Some d, b) -> binder (Choose [true]) [tm d] 1 (bind 1 b [x])
  | SetSt (x, d, b) -> binder Subset [tm d] 1 (bind 1 b [x])
  | SetOf (b, bs) ->
      let (shape, ds) = bounds run sc bs in
      binder (Image shape) ds (List.length bs)
        (bind (List.length bs) b (hints bs))
  | Fcn (bs, b) ->
      let (shape, ds) = bounds run sc bs in
      binder (Function shape) ds (List.length bs)
        (bind (List.length bs) b (hints bs))
  | SetEnum es -> C.TOp (C.Enum, List.map tm es)
  | Tuple es -> C.TOp (C.Tuple, List.map tm es)
  | Product es -> symbol Product (List.map tm es)
  | FcnApp (_, []) -> refuse "a function is applied to no arguments"
  | FcnApp (f, [a]) -> C.TOp (C.Apply, [tm f ; tm a])
  | FcnApp (f, es) ->
      C.TOp (C.Apply, [tm f ; C.TOp (C.Tuple, List.map tm es)])
  | Arrow (a, b) -> symbol Arrow [tm a ; tm b]
  | Rect fs -> symbol (Records (List.map fst fs)) (List.map (fun (_, f) -> tm f) fs)
  | Record fs -> symbol (Record (List.map fst fs)) (List.map (fun (_, f) -> tm f) fs)
  | Dot (f, l) -> symbol (Field l) [tm f]
  | Except (f, us) ->
      let point = function
        | Except_dot l -> Symbol.Label l
        | Except_apply _ -> Symbol.Index in
      let indices = List.concat_map (function
        | Except_dot _ -> []
        | Except_apply a -> [tm a]) in
      symbol (Except (List.map (fun (ps, _) -> List.map point ps) us))
        (tm f :: List.concat_map (fun (ps, a) -> indices ps @ [tm a]) us)
  | Sub (Box, a, v) -> square (tm a) (tm v)
  | Sub (Dia, a, v) -> let (a, v) = angle_parts (tm a) (tm v) in C.mk_angle a v
  | Tsub (Box, a, v) -> C.TBox (square (tm a) (tm v))
  | Tsub (Dia, a, v) ->
      let (a, v) = angle_parts (tm a) (tm v) in C.mk_dia_angle a v
  | Fair (Weak, v, a) -> let (a, v) = fair_parts (tm a) (tm v) in C.mk_WF v a
  | Fair (Strong, v, a) -> let (a, v) = fair_parts (tm a) (tm v) in C.mk_SF v a
  | Sequent sq -> sequent run sc (Deque.to_list sq.context) sq.active
  | Lambda _ -> refuse "a LAMBDA expression is used as a value"
  | Opaque s -> refuse "unknown identifier %s" s
  | At _ -> refuse "the symbol @ is not supported"
  | Bang _ -> refuse "subexpression references are not supported"
  | QuantTuply _ | ChooseTuply _ | SetStTuply _ | SetOfTuply _ | FcnTuply _ ->
      tuply ()
  | Parens _ | With _ | Let _ -> refuse "internal error: not unfolded"

(* An identifier that is not defined, applied to [es]. *)
and declared run sc (m : meaning) (es : C.tm list) : C.tm =
  match m, es with
  | Variable l, [] -> C.TVar (nat (sc.variables - 1 - l))
  | Rigid l, [] -> C.TRigid (nat (sc.rigids - 1 - l))
  | Constant (s, k), _ when List.length es = k -> symbol s es
  | Constant (_, k), _ ->
      refuse "a declared operator with %d parameter(s) is applied to %d \
              argument(s)" k (List.length es)
  | Parameter (l, p), [] ->
      (* it cannot mention the variables that are bound in formulas *)
      C.TParam (l, nat (sc.variables - run.declared), nat p)
  | (Variable _ | Rigid _ | Parameter _), _ :: _ ->
      refuse "an identifier that is not an operator is applied to arguments"
  | Unusable why, _ -> refuse "%s" why
  | Expression _, _ -> refuse "internal error: not unfolded"

(* ENABLED and \cdot of an instantiated module (see `E_wrapper`):
   $EnabledWrapper(LAMBDA xs : A) is \E xs : ENABLED A. A prime that is left
   in A comes from an argument, or from an expression substituted for a
   constant: this is refused, because citing the definition of the formula
   with DEF gives an ordinary ENABLED. *)
and wrapper run sc (e : expr) : C.tm =
  match E_wrapper.of_expr e with
  | Some {enabled = true ; params ; body ; shifted = true} ->
      if List.exists (fun (_, shp) -> shp <> Shape_expr) params then
        refuse "unsupported form of ENABLED";
      let n = List.length params in
      let a = term run (times n push_rigid sc) body in
      let a = at_most 1 "an ENABLED formula of an instantiated module \
                contains a prime of an argument or of a substituted \
                expression (cite the definitions that contain the ENABLED, \
                or the WF or SF, with DEF)" a in
      run.names <- (List.map fst params, C.TEnabled a) :: run.names;
      binder (Exists (List.init n (fun _ -> false))) [] n (C.TEnabled a)
  | Some {enabled = false} -> builtin Cdot []
  | Some _ | None -> refuse "an unknown operator is applied to arguments"

(* The shape of a list of bounds, and the domains, which are outside of the
   scope of the bounds. *)
and bounds run sc (bs : bounds) : bool list * C.tm list =
  let domain previous (_, _, dom) = match dom with
    | No_domain -> (None, None)
    | Domain d -> let d = Some (term run sc d) in (d, d)
    | Ditto when previous = None -> refuse "malformed list of bounds"
    | Ditto -> (previous, previous) in
  let (_, ds) = List.fold_left_map domain None bs in
  (List.map Option.is_some ds, List.filter_map Fun.id ds)

and hints (bs : bounds) = List.map (fun (x, _, _) -> x) bs

(* ASSUME ... PROVE [goal] as a formula, with constants only: \A for a
   constant, => for an assumption. Whether an assumption is hidden, and its
   time, do not change its meaning. *)
and sequent run sc (hs : hyp list) (goal : expr) : C.tm =
  match hs with
  | [] -> term run sc goal
  | h :: hs ->
      let forall shape ds x =
        let b = sequent run (push_rigid sc) hs goal in
        run.names <- ([x], b) :: run.names;
        binder (Forall shape) ds 1 b in
      match h.core with
      | Fact (f, _, _) ->
          let f = term run sc f in
          C.TImp (f, sequent run (push sc fact) hs goal)
      | Fresh (x, Shape_expr, Constant, Unbounded) -> forall [false] [] x
      | Fresh (x, Shape_expr, Constant, Bounded (d, _)) ->
          forall [true] [term run sc d] x
      | Fresh (x, _, _, _) ->
          refuse "a nested ASSUME declares the parameter %s, which is not a \
                  constant" x.core
      | Flex x -> refuse "a nested ASSUME declares the variable %s" x.core
      | Defn _ | FreshTuply _ ->
          refuse "unsupported hypothesis in a nested ASSUME"


(****************************************************************************)
(* The context                                                              *)
(****************************************************************************)

type content =
  | Nothing
  | Assumption of { usable : bool ; formula : C.tm }
  | Unknown_assumption of { usable : bool ; reason : string }
  | Proved of E_provenance.proved * Util.hint list * C.hyp
  | Omitted of E_provenance.proved * string option

type t = {
  context : hyp array ;
  contents : content array ;
  goal : C.tm ;
  names : (Util.hint list * C.tm) list ;
}

let meanings (hyps : hyp array) : meaning array =
  let context = Array.make (Array.length hyps) fact in
  let variables = ref 0 in
  Array.iteri begin fun p h ->
    context.(p) <- match h.core with
      | Flex _ -> incr variables; Variable (!variables - 1)
      | Fresh (x, shp, Constant, _) ->
          Constant (Declared (p, x.core), match shp with
            | Shape_expr -> 0
            | Shape_op k -> k)
      | Fresh (_, Shape_expr, State, _) -> Parameter (C.PState, p)
      | Fresh (_, Shape_expr, Action, _) -> Parameter (C.PAction, p)
      | Fresh (_, Shape_expr, Temporal, _) -> Parameter (C.PTemporal, p)
      | Fresh (x, Shape_op _, (State | Action | Temporal), _) ->
          Unusable (x.core ^ " is not a declared CONSTANT operator")
      | Fresh (x, _, Unknown, _) ->
          Unusable ("the level of the identifier " ^ x.core ^ " is unknown")
      | FreshTuply _ -> Unusable "tuple declarations are not supported"
      | Defn ({core = Operator (x, _) | Bpragma (x, _, _)}, _, _, _)
          when E_wrapper.is_reserved x.core ->
          Unusable ("the definition of " ^ x.core ^ " cannot be unfolded: \
            this name is reserved for the ENABLED and the \\cdot of \
            instantiated modules")
      | Defn (d, _, _, _) ->
          (* the body sees the hypotheses before the definition *)
          local { context ; size = p ; locals = [] ; variables = 0 ; rigids = 0 } d
      | Fact _ -> fact
  end hyps;
  context

(* A proved fact. ASSUME Ps, NEW VARIABLE xs, Hs PROVE C has its own form. *)
let derived run sc (e : expr) : Util.hint list * C.hyp =
  let is_flex h = match h.core with Flex _ -> true | _ -> false in
  match head run sc e with
  | (sc, {core = Sequent sq})
      when Deque.find sq.context is_flex <> None ->
      let rec go sc ps xs hs = function
        | {core = Fact (f, _, _)} :: rest ->
            let f = term run sc f in
            let sc = push sc fact in
            if xs = [] then go sc (f :: ps) xs hs rest
            else go sc ps xs (f :: hs) rest
        | {core = Flex x} :: rest when hs = [] ->
            go (push_variable sc) ps (x :: xs) hs rest
        | h :: _ ->
            refuse "it declares %s before the declaration of its variables \
                    (NEW VARIABLE), or in another place that the rules do not \
                    support; only hypotheses may come before the variables.  \
                    Restate it as a step of the current proof, of the form \
                    ASSUME NEW VARIABLE x PROVE F => G, prove that step from \
                    this fact, and cite the step" (hyp_name h)
        | [] ->
            (List.rev xs,
             C.Derived (List.rev ps, nat (List.length xs), List.rev hs,
                        term run sc sq.active))
      in
      go sc [] [] [] (Deque.to_list sq.context)
  | _ -> ([], C.Derived ([], C.Zero_nat, [], term run sc e))

let content run sc (p : int) (h : hyp) : content =
  let before = { sc with size = p } in
  let assumption vis formula =
    let usable = vis = Visible in
    match formula () with
    | formula -> Assumption { usable ; formula }
    | exception Refuse reason -> Unknown_assumption { usable ; reason } in
  match h.core with
  | Flex _ | Defn _ | Fresh (_, _, _, Unbounded) -> Nothing
  | Fresh (x, _, _, Bounded (dom, vis)) ->
      assumption vis (fun () ->
        let x = declared run sc sc.context.(p) [] in
        C.TOp (C.In, [x ; term run before dom]))
  | FreshTuply (xs, _) ->
      refuse "the context contains the tuple declaration <<%s>> (from PICK, \
              TAKE or NEW with a tuple), which the rules for temporal \
              quantifiers do not support"
        (String.concat ", " (List.map (fun (x : Util.hint) -> x.core) xs))
  (* The time of a fact is not used: it says that the formula, when it is
     true, stays true, and not that more is assumed than the formula. *)
  | Fact (e, vis, _) ->
      begin match E_provenance.proved h, vis with
        | None, _ -> assumption vis (fun () -> term run before e)
        | Some proved, Hidden -> Omitted (proved, None)
        | Some proved, Visible ->
            begin match derived run before e with
              | (xs, hyp) -> Proved (proved, xs, hyp)
              | exception Refuse reason -> Omitted (proved, Some reason)
            end
      end

let view (sq : E_t.sequent) : t =
  let hyps = Array.of_list (Deque.to_list sq.context) in
  let is_flex h = match h.core with Flex _ -> true | _ -> false in
  let variables =
    Array.fold_left (fun n h -> if is_flex h then n + 1 else n) 0 hyps in
  let run = { declared = variables ; nodes = 0 ; names = [] } in
  let sc = { context = meanings hyps ; size = Array.length hyps ;
             locals = [] ; variables ; rigids = 0 } in
  let contents = Array.mapi (content run sc) hyps in
  let goal =
    try term run sc sq.active
    with Refuse msg -> refuse "the goal cannot be analysed: %s" msg in
  { context = hyps ; contents ; goal ; names = run.names }

(* An assumption without translation is an arbitrary formula. It may be a
   formula of which nothing is known, not even that it is well-formed; then
   the proof of a fact that declares variables says nothing about their
   values, and such facts are not sent. The number of the formula is not the
   position of a hypothesis: the declaration NEW STATE s \in S has already a
   parameter for s. *)
let obligation (v : t) : C.obligation =
  let is_unknown = function
    | Unknown_assumption _ -> true
    | Nothing | Assumption _ | Proved _ | Omitted _ -> false in
  let unknown = Array.exists is_unknown v.contents in
  let size = Array.length v.contents in
  let hypothesis p = function
    | Nothing | Omitted _ -> []
    | Assumption {usable ; formula} -> [C.Assumed (usable, formula)]
    | Unknown_assumption _ ->
        [C.Assumed (false, C.TParam (C.PTemporal, C.Zero_nat, nat (size + p)))]
    | Proved (_, _, C.Derived (_, C.Suc _, _, _)) when unknown -> []
    | Proved (_, _, hyp) -> [hyp] in
  C.Obligation
    (List.concat (Array.to_list (Array.mapi hypothesis v.contents)), v.goal)
