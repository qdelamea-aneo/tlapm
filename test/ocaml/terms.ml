(* Evaluation of the terms of the verified checker. See the interface. *)
open Tlapm_lib
open Semantics
module C = Expr.Ee_checker.Ee_checker
module Symbol = Expr.Ee_translate.Symbol
module B = Builtin
open C

exception Wrong of string
let wrong fmt = Printf.ksprintf (fun s -> raise (Wrong s)) fmt

type model = {
    interpretation : interpretation ;
    context : (string * meaning) array ;
}

let rec int = function Zero_nat -> 0 | Suc n -> 1 + int n


(****************************************************************************)
(* The operators that the tests generate                                    *)
(****************************************************************************)

let lists n xs = List.concat_map (fun k -> tuples k xs) (List.init (n + 1) Fun.id)

let builtins = B.[
    STRING; BOOLEAN; Int; Real; Infinity; SUBSET; UNION; DOMAIN; Uminus; Seq;
    Len; Head; Tail; Equiv; Subseteq; Notmem; Cap; Cup; Times; Ratio;
    Quotient; Remainder; Exp; Lteq; Lt; Gteq; Gt; Divides; Range; BSeq; Cat;
    Append; SelectSeq; SubSeq ]

let symbols : Symbol.t list Lazy.t = lazy begin
    let strings = ["0"; "a"; "b"; ""; " "; "0 1"; "a\" \"b"; "constant 0 \"a\""] in
    let short = ["0"; "a"; "b"] in
    let shapes = List.filter (( <> ) []) (lists 3 [true; false]) in
    let points = List.map (function "[]" -> Symbol.Index | l -> Label l)
        ("[]" :: short) in
    let paths = List.filter (( <> ) []) (lists 2 points) in
    List.concat [
        List.concat_map (fun k ->
            List.map (fun x -> Symbol.Declared (k, x))
                ["x"; "y"; "z"; "c"; "d"; "e"; "G"; "S"; "k"])
            (List.init 40 Fun.id);
        List.map (fun s -> Symbol.String s) strings;
        List.concat_map (fun m -> List.map (fun n -> Symbol.Decimal (m, n))
            ["0"; "1"; "01"]) ["0"; "1"; "00"];
        List.map (fun b -> Symbol.Builtin b) builtins;
        [Symbol.Product; Symbol.Arrow; Symbol.Subset];
        List.map (fun ls -> Symbol.Records ls) (lists 2 short);
        List.map (fun ls -> Symbol.Record ls) (lists 2 short);
        List.map (fun l -> Symbol.Field l) strings;
        List.map (fun us -> Symbol.Except us) (lists 2 paths);
        List.concat_map (fun n -> [Symbol.Case (n, true); Case (n, false)])
            [0; 1; 2; 3];
        List.concat_map (fun ds -> [Symbol.Forall ds; Exists ds; Choose ds;
            Image ds; Function ds]) shapes;
        ]
    end

let table = lazy begin
    let table = Hashtbl.create 2000 in
    List.iter (fun s -> Hashtbl.add table (Symbol.name s) s)
        (Lazy.force symbols);
    table
    end

let same_names () =
    let seen = Hashtbl.create 2000 in
    List.filter_map (fun s ->
        let name = Symbol.name s in
        match Hashtbl.find_opt seen name with
        | Some t when t <> s -> Some (name, name)
        | _ -> Hashtbl.replace seen name s; None)
        (List.sort_uniq compare (Lazy.force symbols))

let symbol name = match Hashtbl.find_opt (Lazy.force table) name with
    | Some s -> s
    | None -> wrong "unknown symbol %s" name


(****************************************************************************)

let is_true v = v = Bool true

(* the constant operator applied to values *)
let operator m (s : Symbol.t) (vs : value list) w : value =
    let i = m.interpretation in
    match s, vs with
    | Declared (k, x), _ ->
        let (y, Meaning f) =
            if k < Array.length m.context then m.context.(k)
            else wrong "no hypothesis %d" k in
        if x <> y then wrong "the constant %s is called %s" y x;
        f (List.map constant vs) w
    | String s, [] -> Str s
    | Decimal (a, b), [] -> unspecified i (a ^ "." ^ b) []
    | Builtin b, _ -> Semantics.operator i b vs
    | Product, _ -> unspecified i "\\X" vs
    | Arrow, [_; _] -> unspecified i "->" vs
    | Records ls, _ when List.length ls = List.length vs ->
        let (ls, vs) = List.split (List.sort compare (List.combine ls vs)) in
        unspecified i ("[:] " ^ String.concat " " ls) vs
    | Record ls, _ when List.length ls = List.length vs ->
        record (List.combine ls vs)
    | Field l, [f] -> apply i f (Str l)
    | Case (n, other), _ when List.length vs = 2 * n + Bool.to_int other ->
        let rec go found = function
            | p :: v :: rest -> go (if is_true p then v :: found else found) rest
            | rest ->
                match found, rest with
                | [], [v] -> v
                | _ -> i.choose (List.sort_uniq compare found) in
        go [] vs
    | Except us, f :: vs ->
        let take = function v :: vs -> (v, vs) | [] -> wrong "EXCEPT" in
        let change (f, vs) path =
            let (path, vs) = List.fold_left (fun (path, vs) p -> match p with
                | Symbol.Label l -> (Str l :: path, vs)
                | Symbol.Index -> let (v, vs) = take vs in (v :: path, vs))
                ([], vs) path in
            let (v, vs) = take vs in
            (update i f (List.rev path) v, vs) in
        let (f, rest) = List.fold_left change (f, vs) us in
        if rest <> [] then wrong "EXCEPT";
        f
    | _ -> wrong "symbol %s with %d arguments" (Symbol.name s) (List.length vs)

let quantifier m (s : Symbol.t) (domains : value list) n
        (body : value list -> value) : value =
    let i = m.interpretation in
    let shape = match s with
        | Forall ds | Exists ds | Choose ds | Image ds | Function ds -> ds
        | Subset -> [true]
        | _ -> wrong "%s is not a binder" (Symbol.name s) in
    let rec values domains = function
        | [] -> if domains <> [] then wrong "too many domains"; []
        | false :: shape -> universe :: values domains shape
        | true :: shape -> match domains with
            | d :: domains -> elements i d :: values domains shape
            | [] -> wrong "missing domain" in
    if List.length shape <> n then wrong "number of bound identifiers";
    let arguments = List.fold_right (fun vs rest ->
        List.concat_map (fun v -> List.map (fun r -> v :: r) rest) vs)
        (values domains shape) [[]] in
    let holds vs = is_true (body vs) in
    match s with
    | Forall _ -> Bool (List.for_all holds arguments)
    | Exists _ -> Bool (List.exists holds arguments)
    | Choose _ -> i.choose (List.map List.hd (List.filter holds arguments))
    | Subset -> set (List.map List.hd (List.filter holds arguments))
    | Image _ -> set (List.map body arguments)
    | _ -> func (List.map (fun vs ->
        ((match vs with [v] -> v | _ -> tuple vs), body vs)) arguments)


let step s t = world [| s; t |] 1 0

let rec value m ~variables ~rigids ~bound (e : tm) w : value =
    let value' = value m ~variables ~rigids ~bound in
    let v e = value' e w in
    let truth e = is_true (v e) in
    let nth what xs i = match List.nth_opt xs i with
        | Some x -> x
        | None -> wrong "%s %d is not bound" what i in
    match e with
    | TVar i -> List.nth (current w) (nth "variable" variables (int i))
    | TRigid i -> nth "rigid identifier" rigids (int i)
    | TParam (_, k, p) ->
        if int k <> bound then wrong "wrong depth of a parameter";
        let (_, Meaning f) = m.context.(int p) in
        f [] w
    | TBool b -> Bool b
    | TOp (Num n, []) -> Semantics.Num (int_of_string n)
    | TOp (Plus, [a; b]) -> Semantics.operator m.interpretation B.Plus [v a; v b]
    | TOp (Minus, [a; b]) -> Semantics.operator m.interpretation B.Minus [v a; v b]
    | TOp (Nats, []) -> Semantics.operator m.interpretation B.Nat []
    | TOp (In, [a; b]) -> Semantics.operator m.interpretation B.Mem [v a; v b]
    | TOp (SetMinus, [a; b]) ->
        Semantics.operator m.interpretation B.Setminus [v a; v b]
    | TOp (Enum, es) -> set (List.map v es)
    | TOp (Tuple, es) -> tuple (List.map v es)
    | TOp (Apply, [f; a]) -> apply m.interpretation (v f) (v a)
    | TOp (If, [p; a; b]) -> let a = v a and b = v b in if truth p then a else b
    | TOp (Name s, es) -> operator m (symbol s) (List.map v es) w
    | TOp _ -> wrong "wrong number of arguments"
    | TBind (Name s, n, ds, b) ->
        quantifier m (symbol s) (List.map v ds) (int n) (fun vs ->
            value m ~variables ~bound b w
                ~rigids:(List.fold_left (fun rs v -> v :: rs) rigids vs))
    | TBind _ -> wrong "a binder without name"
    | TEq (a, b) -> Bool (v a = v b)
    | TNot a -> Bool (not (truth a))
    | TAnd (a, b) -> Bool (truth a && truth b)
    | TOr (a, b) -> Bool (truth a || truth b)
    | TImp (a, b) -> Bool (not (truth a) || truth b)
    | TPrime a -> value' a (next w)
    | TEnabled a ->
        let s = current w in
        Bool (List.exists (fun t -> is_true (value' a (step s t)))
            (tuples (List.length s) universe))
    | TSquare (a, u) -> Bool (truth a || v u = value' u (next w))
    | TBox a -> Bool (List.for_all (fun w -> is_true (value' a w)) (suffixes w))
    | TEE a ->
        let variables = List.length (current w) :: variables in
        Bool (List.exists (fun w ->
            is_true (value m ~variables ~rigids ~bound:(bound + 1) a w))
            (m.interpretation.variants w))

let holds m ~variables e w = is_true (value m ~variables ~rigids:[] ~bound:0 e w)

let hypothesis_holds m ~variables h w = match h with
    | Assumed (_, a) -> holds m ~variables a w
    | Derived (ps, k, hs, c) ->
        let all bound variables es w = List.for_all (fun e ->
            is_true (value m ~variables ~rigids:[] ~bound e w)) es in
        let rec go bound variables w =
            if bound < int k then
                let variables = List.length (current w) :: variables in
                List.for_all (go (bound + 1) variables) (extensions w)
            else
                not (all bound variables hs w) || all bound variables [c] w in
        not (all 0 variables ps w) || go 0 variables w


let rec show (e : tm) : string =
    let p = Printf.sprintf in
    let list es = String.concat ", " (List.map show es) in
    match e with
    | TVar i -> p "v%d" (int i)
    | TRigid i -> p "r%d" (int i)
    | TParam (_, k, q) -> p "param(%d, %d)" (int k) (int q)
    | TBool b -> if b then "TRUE" else "FALSE"
    | TOp (s, es) -> p "%s(%s)" (sym s) (list es)
    | TBind (s, n, ds, b) -> p "%s %d (%s) : (%s)" (sym s) (int n) (list ds) (show b)
    | TEq (a, b) -> p "(%s = %s)" (show a) (show b)
    | TNot a -> p "~%s" (show a)
    | TAnd (a, b) -> p "(%s /\\ %s)" (show a) (show b)
    | TOr (a, b) -> p "(%s \\/ %s)" (show a) (show b)
    | TImp (a, b) -> p "(%s => %s)" (show a) (show b)
    | TPrime a -> p "(%s)'" (show a)
    | TEnabled a -> p "ENABLED (%s)" (show a)
    | TSquare (a, v) -> p "[%s]_(%s)" (show a) (show v)
    | TBox a -> p "[](%s)" (show a)
    | TEE a -> p "(\\EE : %s)" (show a)

and sym = function
    | Num n -> n | Plus -> "+" | Minus -> "-" | Nats -> "Nat" | In -> "\\in"
    | SetMinus -> "\\" | Enum -> "{}" | Tuple -> "<<>>" | Apply -> "[]"
    | If -> "IF" | Name s -> "`" ^ s ^ "`"
