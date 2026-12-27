(* Random test of the facts of instances: which assumptions the theorems of an
instance have, and what a proof that cites them can use.

As in names_test, a family of modules is written as text, together with a model
of what each name means: here a formula over constants with the values 1..3.
The model also knows the assumptions that hold at each place. Every theorem
that is written without a proof is the strongest consequence of these
assumptions for the visible constants, so that it is false as soon as an
assumption is lost. The families are elaborated, and for all values of the
constants:

A. In each module, also in its copies, every theorem holds where the
   assumptions of its context hold.
B. The assumptions of the context of a module are those of the model.
C. A name of an instance has the value of the model. The hypotheses that a
   theorem of an instance got follow from the assumptions of the instantiated
   module.
D. `Main` and its submodule `Z` contain theorems `BY I!T, ... DEF ...`, some of
   which are false. The obligations of a false theorem do not all hold.

No prover is used. The test does not notice a hypothesis that is not needed.

Usage: facts_test.exe [COUNT [SEED [sany]]]
(SANY refuses a few of the families, see names_test.) *)
open Tlapm_lib
open Tlapm_lib__
open Property
open Expr.T

module SM = Map.Make (String)
module SS = Set.Make (String)
module IS = Set.Make (Int)

let spf = Printf.sprintf
let commas = String.concat ", "


(* The model. *)

type term =
    | Number of int
    | False
    | Const of string * int
        (* the name of a constant, and the number of its declaration *)
    | Par of int  (* a parameter, or a bound identifier *)
    | Equal of term * term
    | Among of term * int list
    | Not of term
    | All_of of term list
    | One_of of term list
    | Imp of term * term
    | Cond of term * term * term
    | Every of int * int list * term
    | Some_of of int * int list * term

type kind =
    | Value
    | Formula
    | Rule  (* the name of a theorem ASSUME/PROVE, only cited *)

type entity = {
    comps: (string * int list) list ;  (* as in names_test *)
    term: term ;
    kind: kind ;
    fact: bool ;
    hyps: term list ;  (* the assumptions that a fact may have *)
}

type modul = {
    name: string ;
    path: string ;
    parent: modul option ;
    mutable lines: string list ;  (* the last one first *)
    mutable ctx: entity SM.t ;
    mutable inherited: SS.t ;
    mutable exports: entity SM.t ;
    mutable consts: int SM.t ;
    mutable inherited_consts: SS.t ;
    mutable params: (string * int) list ;
    mutable mods: modul SM.t ;
    mutable submods: modul SM.t ;
    mutable insts: SS.t ;
    mutable known: (int * term) list ;  (* the assumptions known here *)
    mutable own: (int * term) list ;  (* those that EXTENDS brings *)
}

type theorem = {
    place: string ;
    line: string ;
    valid: bool Lazy.t ;
}

type state = {
    random: Random.State.t ;
    sany: bool ;
    mutable last: int ;
    mutable theorems: theorem list ;  (* those with a proof *)
    mutable all: modul list ;
}

let fresh s = s.last <- s.last + 1 ; s.last
let below s n = Random.State.int s.random n
let chance s p = Random.State.float s.random 1. < p
let choose s xs = List.nth xs (below s (List.length xs))

let entity_name e = String.concat "!" (List.map fst e.comps)

let rec subst su t =
    let r = subst su in
    match t with
    | Const _ | Par _ when List.mem_assoc t su -> List.assoc t su
    | Number _ | False | Const _ | Par _ -> t
    | Equal (a, b) -> Equal (r a, r b)
    | Among (a, ns) -> Among (r a, ns)
    | Not a -> Not (r a)
    | All_of ts -> All_of (List.map r ts)
    | One_of ts -> One_of (List.map r ts)
    | Imp (a, b) -> Imp (r a, r b)
    | Cond (a, b, c) -> Cond (r a, r b, r c)
    | Every (k, ns, a) -> Every (k, ns, r a)
    | Some_of (k, ns, a) -> Some_of (k, ns, r a)

let rec fold f acc t =
    let acc = f acc t in
    match t with
    | Number _ | False | Const _ | Par _ -> acc
    | Equal (a, b) | Imp (a, b) -> List.fold_left (fold f) acc [a ; b]
    | Among (a, _) | Not a | Every (_, _, a) | Some_of (_, _, a) ->
        fold f acc a
    | All_of ts | One_of ts -> List.fold_left (fold f) acc ts
    | Cond (a, b, c) -> List.fold_left (fold f) acc [a ; b ; c]

let size = fold (fun n _ -> n + 1) 0

(* The numbers of the constants in the terms. *)
let constants ts =
    let add set = function Const (_, k) -> IS.add k set | _ -> set in
    List.fold_left (fold add) IS.empty ts

type value =
    | VNum of int
    | VBool of bool
    | VSet of value list
    | VFun of (value list -> value)
    | VLazy of value Lazy.t
    | VFact  (* the place of a fact in the context *)

exception Unknown of string
let unknown fmt = Printf.ksprintf (fun what -> raise (Unknown what)) fmt
let wrong path fmt = Printf.ksprintf (fun s -> failwith (path ^ ": " ^ s)) fmt

let truth = function
    | VBool b -> b
    | _ -> unknown "a formula without a truth value"

(* The value of a term. `v` and `pars` give the values of the constants and of
the parameters. *)
let rec value v pars t =
    let ev = value v pars in
    let holds t = truth (ev t) in
    let instance k a n = truth (value v ((k, VNum n) :: pars) a) in
    match t with
    | Number n -> VNum n
    | False -> VBool false
    | Const (_, k) -> VNum (List.assoc k v)
    | Par k -> List.assoc k pars
    | Equal (a, b) -> VBool (ev a = ev b)
    | Among (a, ns) -> VBool (List.exists (fun n -> ev a = VNum n) ns)
    | Not a -> VBool (not (holds a))
    | All_of ts -> VBool (List.for_all holds ts)
    | One_of ts -> VBool (List.exists holds ts)
    | Imp (a, b) -> VBool (not (holds a) || holds b)
    | Cond (a, b, c) -> if holds a then ev b else ev c
    | Every (k, ns, a) -> VBool (List.for_all (instance k a) ns)
    | Some_of (k, ns, a) -> VBool (List.exists (instance k a) ns)

let holds v t = truth (value v [] t)

(* All values of the constants with these numbers. *)
let rec valuations = function
    | [] -> [[]]
    | k :: ks ->
        let rest = valuations ks in
        List.concat_map (fun n -> List.map (fun v -> (k, n) :: v) rest)
            [1 ; 2 ; 3]

let max_constants = 6

(* Whether the assumptions `known` imply `goal`. *)
let follows known goal =
    let ks = IS.elements (constants (goal :: known)) in
    List.length ks > max_constants
    || List.for_all (fun v ->
        not (List.for_all (holds v) known) || holds v goal) (valuations ks)


(* The text of the modules. *)

let names = ["D" ; "E" ; "F" ; "G" ; "H" ; "P" ; "Q" ; "R" ; "T" ; "X"]
let instance_names = ["I" ; "J" ; "K"]
let constant_names = ["c" ; "d" ; "e"]
let submodule_names = ["S" ; "U" ; "V" ; "W" ; "Y"]

let emit m fmt = Printf.ksprintf (fun line -> m.lines <- line :: m.lines) fmt

let is_free m name =
    not (SM.mem name m.ctx || SM.mem name m.consts || SM.mem name m.mods
         || SS.mem name m.insts)

let fresh_name s m pool =
    match List.filter (is_free m) pool with
    | [] -> None
    | free -> Some (choose s free)

let rec ancestors m =
    match m.parent with
    | Some p -> p.name :: ancestors p
    | None -> []

let entities m = List.map snd (SM.bindings m.ctx)
let of_kind m kind =
    List.filter (fun e -> e.kind = kind && size e.term < 80) (entities m)

(* An occurrence of the entity, with arguments for its parameters: its text
and its term. `extra` are the parameters in scope. *)
let rec use s m e extra depth =
    let su = ref [] in
    let component (name, params) =
        let args = List.map (fun p ->
            let (text, term) = a_value s m extra (depth + 1) in
            su := (Par p, term) :: !su ;
            text) params in
        if args = [] then name else spf "%s(%s)" name (commas args) in
    let text = String.concat "!" (List.map component e.comps) in
    (text, subst !su e.term)

and a_value s m extra depth =
    let consts = List.map (fun c -> `Const c) (SM.bindings m.consts) in
    let values = if depth > 1 then []
        else List.map (fun e -> `Entity e) (of_kind m Value) in
    let extras = List.map (fun x -> `Extra x) extra in
    let all = consts @ consts @ values @ extras @ extras in
    if all = [] || chance s 0.25 then
        let n = 1 + below s 3 in
        (string_of_int n, Number n)
    else match choose s all with
        | `Const (c, k) -> (c, Const (c, k))
        | `Extra x -> x
        | `Entity e -> use s m e extra depth

let two_values s =
    let k = 1 + below s 3 in
    List.filter (fun n -> n <> k) [1 ; 2 ; 3]

let set ns = "{" ^ commas (List.map string_of_int ns) ^ "}"

let atom s m extra =
    let formulas = of_kind m Formula in
    if formulas <> [] && chance s 0.4 then use s m (choose s formulas) extra 0
    else
        let (a, ta) = a_value s m extra 0 in
        if chance s 0.35 then
            let ns = two_values s in
            (spf "%s \\in %s" a (set ns), Among (ta, ns))
        else
            let (b, tb) = a_value s m extra 0 in
            if chance s 0.7 then (spf "%s = %s" a b, Equal (ta, tb))
            else (spf "%s # %s" a b, Not (Equal (ta, tb)))

let formula s m extra =
    match below s 10 with
    | k when k < 5 -> atom s m extra
    | k when k < 8 ->
        let (a, ta) = atom s m extra in
        let (b, tb) = atom s m extra in
        begin match below s 3 with
        | 0 -> (spf "(%s) /\\ (%s)" a b, All_of [ta ; tb])
        | 1 -> (spf "(%s) \\/ (%s)" a b, One_of [ta ; tb])
        | _ -> (spf "(%s) => (%s)" a b, Imp (ta, tb))
        end
    | _ ->
        let k = fresh s in
        let z = spf "z%d" k in
        let bound = (z, Par k) in
        let (a, ta) = atom s m (bound :: bound :: extra) in
        let (b, tb) = a_value s m extra 0 in
        let same = Equal (Par k, tb) in
        if chance s 0.5 then
            (spf "\\E %s \\in {1, 2} : (%s) /\\ %s = %s" z a z b,
             Some_of (k, [1 ; 2], All_of [ta ; same]))
        else
            (spf "\\A %s \\in {1, 2} : (%s) \\/ %s = %s" z a z b,
             Every (k, [1 ; 2], One_of [ta ; same]))

let define m ~local e =
    let name = entity_name e in
    m.ctx <- SM.add name e m.ctx ;
    m.inherited <- SS.remove name m.inherited ;
    if not local then m.exports <- SM.add name e m.exports

(* `EXTENDS x` in `m`, if it is legal, see names_test. *)
let extend m x =
    let own table inherited name =
        if SS.mem name inherited then None else SM.find_opt name table in
    let legal = ref true in
    SM.iter (fun name (e : entity) ->
        match own m.ctx m.inherited name with
        | Some old when old.fact <> e.fact -> legal := false
        | _ -> ()) x.exports ;
    SM.iter (fun name sub ->
        match SM.find_opt name m.mods with
        | Some other when other != sub -> legal := false
        | _ -> ()) x.submods ;
    if !legal then begin
        SM.iter (fun name e ->
            if own m.ctx m.inherited name = None then
                define m ~local:false e) x.exports ;
        SM.iter (fun c k ->
            if not (SS.mem c x.inherited_consts)
                && own m.consts m.inherited_consts c = None then begin
                m.consts <- SM.add c k m.consts ;
                m.inherited_consts <- SS.remove c m.inherited_consts
            end) x.consts ;
        m.params <- List.sort_uniq compare (x.params @ m.params) ;
        let first = SM.union (fun _ sub _ -> Some sub) in
        m.mods <- first m.mods x.submods ;
        m.submods <- first m.submods x.submods ;
        m.insts <- SS.union m.insts x.insts ;
        let more known = known @ List.filter
            (fun (id, _) -> not (List.mem_assoc id known)) x.own in
        m.known <- more m.known ;
        m.own <- more m.own
    end ;
    !legal

(* The strongest formula about the visible constants that follows from the
assumptions and from `hyps`, or sometimes a weaker one. Nothing if it is
trivial. *)
let consequence s m hyps =
    let visible = SM.bindings m.consts in
    let known = hyps @ List.map snd m.known in
    let all = IS.elements (List.fold_left (fun set (_, k) -> IS.add k set)
        (constants known) visible) in
    let rows = if List.length all > max_constants then []
        else List.sort_uniq compare (List.filter_map (fun v ->
            if List.for_all (holds v) known
            then Some (List.map (fun (_, k) -> List.assoc k v) visible)
            else None) (valuations all)) in
    let total = List.length (valuations (List.map snd visible)) in
    if List.length all > max_constants || List.length rows = total then None
    else if rows = [] then Some ("FALSE", False)
    else begin
        let rows = if chance s 0.9 then rows
            else List.sort_uniq compare
                (List.map (fun _ -> 1 + below s 3) visible :: rows) in
        let conjunction row =
            let text = List.map2 (fun (c, _) n -> spf "%s = %d" c n)
                visible row in
            let terms = List.map2 (fun (c, k) n ->
                Equal (Const (c, k), Number n)) visible row in
            (spf "(%s)" (String.concat " /\\ " text), All_of terms) in
        let rows = List.map conjunction rows in
        Some (String.concat " \\/ " (List.map fst rows),
              One_of (List.map snd rows))
    end

let consistent m term =
    let known = term :: List.map snd m.known in
    IS.cardinal (constants known) <= max_constants && not (follows known False)

let definitions m = List.filter_map (fun (name, e) ->
    if e.fact then None else Some name) (SM.bindings m.ctx)

let some_of s count xs =
    if xs = [] then []
    else List.sort_uniq compare (List.init count (fun _ -> choose s xs))

(* A statement for a theorem that cites facts with these terms: one of them, any
formula, or the negation of a conjunction `c = 1 /\ ...`, if possible such that
only a cited fact excludes it. *)
let statement s m cited =
    let known = List.map snd m.known in
    let visible = SM.bindings m.consts in
    let formulas = List.filter (fun (e, _) -> e.kind = Formula) cited in
    match below s 10 with
    | k when k < 3 && formulas <> [] -> snd (List.hd formulas)
    | 3 | 4 -> formula s m []
    | _ ->
        let terms = List.map (fun (_, (_, term)) -> term) cited in
        let all = IS.elements (constants (known @ terms
            @ List.map (fun (c, k) -> Const (c, k)) visible)) in
        let vs = if List.length all > max_constants then []
            else List.filter (fun v -> List.for_all (holds v) known)
                (valuations all) in
        let excluded = List.filter
            (fun v -> not (List.for_all (holds v) terms)) vs in
        match (if excluded = [] then vs else excluded) with
        | [] -> formula s m []
        | _ when visible = [] -> ("FALSE", False)
        | vs ->
            let v = choose s vs in
            let text = List.map (fun (c, k) ->
                spf "%s = %d" c (List.assoc k v)) visible in
            let terms = List.map (fun (c, k) ->
                Equal (Const (c, k), Number (List.assoc k v))) visible in
            (spf "~(%s)" (String.concat " /\\ " text), Not (All_of terms))

let theorems_with_proof s m =
    let facts = List.filter (fun e -> e.fact && size e.term < 200)
        (entities m) in
    if facts <> [] then for _ = 1 to 8 do
        let cited = List.init (1 + below s 3) (fun _ ->
            let e = choose s facts in
            (e, use s m e [] 1)) in
        let (text, term) = statement s m cited in
        let defs = if chance s 0.4 then [] else some_of s 3 (definitions m) in
        let line = spf "THEOREM %s BY %s%s \\* %d" text
            (commas (List.map (fun (_, (text, _)) -> text) cited))
            (if defs = [] then "" else " DEF " ^ commas defs) (fresh s) in
        emit m "%s" line ;
        let known = List.map snd m.known in
        s.theorems <-
            { place = m.path ; line ; valid = lazy (follows known term) }
            :: s.theorems
    done

(* The number of the declaration is in its comment. *)
let constant s m c =
    if SM.mem c m.consts then emit m "CONSTANT %s" c
    else if is_free m c then begin
        let k = fresh s in
        m.consts <- SM.add c k m.consts ;
        m.params <- (c, k) :: m.params ;
        emit m "CONSTANT %s \\* #%d" c k
    end

let definition s m ~local prefix n =
    let params = if chance s 0.3 then [fresh s] else [] in
    let extra = List.map (fun k -> (spf "q%d" k, Par k)) params in
    let head = if params = [] then n
        else spf "%s(%s)" n (commas (List.map fst extra)) in
    let (kind, (text, term)) =
        if chance s 0.65 then (Formula, formula s m extra)
        else if chance s 0.5 then (Value, a_value s m extra 0)
        else
            let (a, ta) = atom s m extra in
            let (b, tb) = a_value s m extra 0 in
            let (c, tc) = a_value s m extra 0 in
            (Value, (spf "IF %s THEN %s ELSE %s" a b c, Cond (ta, tb, tc))) in
    emit m "%s%s == %s" prefix head text ;
    define m ~local { comps = [(n, params)] ; term ; kind ; fact = false ;
                      hyps = [] }

let define_fact m n kind term =
    define m ~local:false
        { comps = [(n, [])] ; term ; kind ; fact = true ; hyps = [] }

let assumption s m =
    let (text, term) = match SM.bindings m.consts with
        | _ :: _ as consts when chance s 0.5 ->
            let (c, k) = choose s consts in
            if chance s 0.4 then
                let n = 1 + below s 3 in
                (spf "%s = %d" c n, Equal (Const (c, k), Number n))
            else if chance s 0.5 then
                let ns = two_values s in
                (spf "%s \\in %s" c (set ns), Among (Const (c, k), ns))
            else
                let (d, k') = choose s consts in
                (spf "%s = %s" c d, Equal (Const (c, k), Const (d, k')))
        | _ -> formula s m [] in
    if consistent m term || chance s 0.05 then begin
        begin match fresh_name s m names with
        | Some n when chance s 0.85 ->
            emit m "ASSUME %s == %s" n text ;
            define_fact m n Formula term
        | _ -> emit m "ASSUME %s" text
        end ;
        let id = fresh s in
        m.known <- m.known @ [(id, term)] ;
        m.own <- m.own @ [(id, term)]
    end

let theorem_without_proof s m =
    let name = fresh_name s m names in
    let consts = SM.bindings m.consts in
    let k = below s 10 in
    let (h, th) = atom s m [] in
    let assumes = name <> None && (k = 6 || k = 7) in
    match consequence s m (if assumes then [th] else []), name with
    | None, _ -> ()
    | Some (text, term), Some n when k < 6 ->
        emit m "THEOREM %s == %s PROOF OMITTED" n text ;
        define_fact m n Formula term
    | Some (text, term), Some n when assumes ->
        emit m "THEOREM %s == ASSUME %s PROVE %s PROOF OMITTED" n h text ;
        define_fact m n Rule (Imp (th, term))
    | Some (text, term), Some n when consts <> [] ->
        let k = fresh s in
        let w = spf "w%d" k in
        let (c, ck) = choose s consts in
        emit m "THEOREM %s == ASSUME NEW %s \\in {1, 2, 3}, %s = %s \
                PROVE (%s) /\\ (%s = %s) PROOF OMITTED" n w w c text w c ;
        let same = Equal (Par k, Const (c, ck)) in
        define_fact m n Rule
            (Every (k, [1 ; 2 ; 3], Imp (same, All_of [term ; same])))
    | Some (text, _), _ -> emit m "THEOREM %s PROOF OMITTED" text

let use_or_hide s m =
    let facts = List.filter_map (fun e ->
        if e.fact && List.for_all (fun (_, params) -> params = []) e.comps
        then Some (entity_name e) else None) (entities m) in
    let facts = some_of s (below s 3) facts in
    let defs = some_of s (below s 3) (definitions m) in
    if facts @ defs <> [] then
        emit m "%s %s%s" (if chance s 0.75 then "USE" else "HIDE")
            (commas facts)
            (if defs = [] then "" else " DEF " ^ commas defs)

let instance s m ~local prefix =
    let candidates = List.filter (fun (n, x) ->
        x != m && not (List.mem n (ancestors m))) (SM.bindings m.mods) in
    let submodules = List.filter (fun (_, x) -> x.parent <> None) candidates in
    let candidates = candidates @ submodules @ submodules in
    if candidates <> [] then begin
        let x = snd (choose s candidates) in
        (* `n == LET L == INSTANCE x IN L!D`; the SANY parser of tlapm refuses
        several forms *)
        let in_let = not s.sany && chance s 0.1 in
        let named = in_let || chance s 0.75 in
        let iname = if in_let then Some (spf "L%d" (fresh s))
            else if named then fresh_name s m instance_names
            else None in
        let param = if iname <> None && not in_let && chance s 0.2
            then let k = fresh s in [(spf "p%d" k, Par k), k] else [] in
        let extra = List.map fst param in
        let legal = ref (not named || iname <> None) in
        if List.length (List.sort_uniq compare (List.map fst x.params))
            < List.length x.params then legal := false ;
        let su = ref [] and withs = ref [] in
        List.iter (fun (c, k) ->
            match SM.find_opt c m.consts with
            | Some k' when chance s 0.5 ->
                su := (Const (c, k), Const (c, k')) :: !su
            | _ ->
                let (text, term) =
                    if extra <> [] && chance s 0.6 then List.hd extra
                    else if chance s 0.5 then
                        let n = 1 + below s 3 in
                        (string_of_int n, Number n)
                    else a_value s m extra 0 in
                withs := spf "%s <- %s" c text :: !withs ;
                su := (Const (c, k), term) :: !su) x.params ;
        let withs = if !withs = [] then ""
            else " WITH " ^ commas (List.rev !withs) in
        let comps = match iname with
            | Some i -> [(i, List.map snd param)]
            | None -> [] in
        let known = List.map snd x.known in
        let made = List.map (fun (_, e) ->
            { e with comps = comps @ e.comps ; term = subst !su e.term ;
              hyps = if not e.fact then []
                else List.sort_uniq compare
                    (List.map (subst !su) (e.hyps @ known)) })
            (SM.bindings x.exports) in
        if in_let then begin
            let made = List.filter (fun e -> e.kind <> Rule) made in
            match fresh_name s m names with
            | Some n when !legal && made <> [] ->
                let e = choose s made in
                let (text, term) = use s m e [] 0 in
                emit m "%s%s == LET %s == INSTANCE %s%s IN %s" prefix n
                    (Option.get iname) x.name withs text ;
                define m ~local { comps = [(n, [])] ; term ; kind = e.kind ;
                                  fact = false ; hyps = [] }
            | _ -> ()
        end else begin
            let made = List.filter (fun e ->
                match SM.find_opt (entity_name e) m.ctx with
                | Some old ->
                    if old.fact <> e.fact then legal := false ;
                    false
                | None ->
                    if not (is_free m (entity_name e)) then legal := false ;
                    true) made in
            if iname = None && not (SS.is_empty (SS.inter x.insts m.insts))
            then legal := false ;
            if !legal then begin
                let head = match iname, extra with
                    | Some i, (p, _) :: _ -> spf "%s(%s) == " i p
                    | Some i, [] -> i ^ " == "
                    | None, _ -> "" in
                emit m "%s%sINSTANCE %s%s" prefix head x.name withs ;
                m.insts <- (match iname with
                    | Some i -> SS.add i m.insts
                    | None -> SS.union m.insts x.insts) ;
                List.iter (define m ~local) made
            end
        end
    end

let rec modul s ?parent ~mods name units =
    let m = match parent with
        | Some p -> {
            name ; path = p.path ^ "!" ^ name ; parent ; lines = [] ;
            ctx = p.ctx ; exports = SM.empty ;
            inherited = SM.fold (fun n _ set -> SS.add n set) p.ctx SS.empty ;
            consts = p.consts ; params = [] ;
            inherited_consts =
                SM.fold (fun c _ set -> SS.add c set) p.consts SS.empty ;
            mods = p.mods ; submods = SM.empty ; insts = p.insts ;
            known = p.known ; own = [] }
        | None -> {
            name ; path = name ; parent ; lines = [] ;
            ctx = SM.empty ; exports = SM.empty ; inherited = SS.empty ;
            consts = SM.empty ; params = [] ; inherited_consts = SS.empty ;
            mods ; submods = SM.empty ; insts = SS.empty ;
            known = [] ; own = [] } in
    let candidates = List.filter
        (fun (n, _) -> not (List.mem n (ancestors m))) (SM.bindings m.mods) in
    (* often the module that declares the constants *)
    let base = List.filter (fun (n, _) -> n = "A") candidates in
    let candidates = candidates @ base @ base in
    let wanted = if candidates = [] then []
        else List.init (below s 4) (fun _ -> snd (choose s candidates)) in
    let extended = List.fold_left (fun extended x ->
        if List.memq x extended || not (extend m x) then extended
        else x :: extended) [] wanted in
    emit m "---- MODULE %s ----" name ;
    if extended <> [] then
        emit m "EXTENDS %s" (commas (List.rev_map (fun x -> x.name) extended)) ;
    if name = "A" then begin
        constant s m "c" ;
        if chance s 0.6 then constant s m "d"
    end ;
    for _ = 1 to units do unit s m done ;
    if name = "Main" then begin
        let z = modul s ~parent:m ~mods:SM.empty "Z" (below s 3) in
        m.lines <- z.lines @ m.lines
    end ;
    if name = "Main" || name = "Z" then theorems_with_proof s m ;
    emit m "====" ;
    s.all <- m :: s.all ;
    m

and unit s m =
    let local = chance s 0.15 in
    let prefix = if local then "LOCAL " else "" in
    match below s 100 with
    | k when k < 5 -> constant s m (choose s constant_names)
    | k when k < 9 -> use_or_hide s m
    | k when k < 22 ->
        Option.iter (definition s m ~local prefix) (fresh_name s m names)
    | k when k < 36 -> assumption s m
    | k when k < 54 -> theorem_without_proof s m
    | k when k < 86 -> instance s m ~local prefix
    | _ ->
        if m.parent = None || chance s 0.35 then begin
            match List.filter
                (fun n -> is_free m n && n <> m.name
                    && not (List.mem n (ancestors m)))
                submodule_names with
            | [] -> ()
            | free ->
                let n = choose s free in
                let sub = modul s ~parent:m ~mods:SM.empty n (2 + below s 4) in
                m.lines <- sub.lines @ m.lines ;
                m.mods <- SM.add n sub m.mods ;
                m.submods <- SM.add n sub m.submods
        end

(* The modules of a family, `Main` last, each a file. *)
let family s =
    let count = 1 + below s 3 in
    let files = List.filteri (fun k _ -> k < count) ["A" ; "B" ; "C"] in
    let add files name units =
        let mods = List.fold_left (fun mods m -> SM.add m.name m mods)
            SM.empty files in
        files @ [modul s ~mods name units] in
    let files = List.fold_left (fun files name ->
        add files name (2 + below s 6)) [] files in
    add files "Main" (6 + below s 8)


(* The elaborated modules. *)

let line_of x =
    match (Util.get_locus x).Loc.start with
    | Loc.Actual p -> p.Loc.line
    | _ -> 0

(* The numbers of the declarations, by file and line. *)
let numbers: (string * int, int) Hashtbl.t = Hashtbl.create 16

let number_declarations modules =
    Hashtbl.reset numbers ;
    List.iter (fun m -> List.iteri (fun i line ->
        match String.index_opt line '#' with
        | Some j when String.starts_with ~prefix:"CONSTANT" line ->
            let number =
                String.sub line (j + 1) (String.length line - j - 1) in
            Hashtbl.replace numbers (m.name, i + 1) (int_of_string number)
        | _ -> ()) (List.rev m.lines)) modules

let number hyp =
    let file = Filename.remove_extension
        (Filename.basename (Util.get_locus hyp).Loc.file) in
    match Hashtbl.find_opt numbers (file, line_of hyp) with
    | Some k -> k
    | None -> unknown "the constant at %s, line %d" file (line_of hyp)

(* The values in the context `cx` for the values `v` of the constants. The
values of the definitions are stored in `memo`, by their positions. *)
type world = {
    v: (int * int) list ;
    memo: (int, value) Hashtbl.t ;
    cx: ctx ;
}

let rec eval w env e =
    let ev = eval w env in
    let holds e = truth (ev e) in
    match e.core with
    | Num (n, "") -> VNum (int_of_string n)
    | Parens (e, _) | With (e, _) -> ev e
    | Internal Builtin.TRUE -> VBool true
    | Internal Builtin.FALSE -> VBool false
    | Apply ({core = Internal op}, args) ->
        begin match op, args with
        | Builtin.Eq, [a ; b] -> VBool (ev a = ev b)
        | Builtin.Neq, [a ; b] -> VBool (ev a <> ev b)
        | Builtin.Conj, [a ; b] -> VBool (holds a && holds b)
        | Builtin.Disj, [a ; b] -> VBool (holds a || holds b)
        | Builtin.Implies, [a ; b] -> VBool (not (holds a) || holds b)
        | Builtin.Equiv, [a ; b] -> VBool (holds a = holds b)
        | Builtin.Neg, [a] -> VBool (not (holds a))
        | Builtin.Mem, [a ; b] ->
            let x = ev a in
            VBool (List.exists (fun y -> x = y) (elements (ev b)))
        | _ -> unknown "built-in operator"
        end
    | SetEnum es -> VSet (List.map ev es)
    | If (a, b, c) -> if holds a then ev b else ev c
    | List (And, es) -> VBool (List.for_all holds es)
    | List (_, es) -> VBool (List.exists holds es)
    | Ix n when n <= List.length env ->
        begin match List.nth env (n - 1) with
        | VLazy x -> Lazy.force x
        | x -> x
        end
    | Ix n -> eval_at w (Deque.size w.cx - (n - List.length env))
    | Lambda (vs, body) ->
        VFun (fun args ->
            if List.length args <> List.length vs then unknown "arity" ;
            eval w (List.rev_append args env) body)
    | Apply (f, args) ->
        begin match ev f with
        | VFun f -> f (List.map ev args)
        | _ -> unknown "application"
        end
    | Let (defs, body) ->
        let env = List.fold_left (fun env df ->
            match df.core with
            | Operator (_, e) -> eval w env e :: env
            | _ -> unknown "LET") env defs in
        eval w env body
    | Quant (q, bounds, body) ->
        let domain = ref [] in
        let domains = List.map (fun (_, _, d) ->
            begin match d with
            | Domain d -> domain := elements (ev d)
            | Ditto -> ()
            | No_domain -> unknown "no domain"
            end ;
            !domain) bounds in
        let rec quantify env = function
            | [] -> truth (eval w env body)
            | d :: ds ->
                let instance x = quantify (x :: env) ds in
                if q = Forall then List.for_all instance d
                else List.exists instance d in
        VBool (quantify env domains)
    | Sequent sq -> VBool (sequent w env 0 sq)
    | _ -> unknown "expression"

and elements = function
    | VSet xs -> xs
    | _ -> unknown "set"

(* Whether the sequent holds if its first `skipped` hypotheses do. *)
and sequent w env skipped sq =
    match Deque.front sq.context with
    | None -> truth (eval w env sq.active)
    | Some (h, context) ->
        let rest x =
            sequent w (x :: env) (skipped - 1) { sq with context } in
        match h.core with
        | Fact (e, _, _) ->
            skipped <= 0 && not (truth (eval w env e)) || rest VFact
        | Fresh (_, _, _, Bounded (d, _)) ->
            List.for_all rest (elements (eval w env d))
        | _ -> unknown "hypothesis"

(* The hypothesis at this position of the context. *)
and eval_at w position =
    match Hashtbl.find_opt w.memo position with
    | Some x -> x
    | None ->
        let x = match Deque.nth w.cx position with
            | Some ({core = Fresh _} as h) -> VNum (List.assoc (number h) w.v)
            | Some {core = Defn ({core = Operator (_, e)}, _, _, _)} ->
                eval { w with cx = Deque.first_n w.cx position } [] e
            | _ -> unknown "identifier" in
        Hashtbl.replace w.memo position x ;
        x

(* Whether the first `n` hypotheses of the sequent hold. *)
let rec hypotheses_hold w env n sq =
    n = 0 ||
    match Deque.front sq.context with
    | Some ({core = Fact (e, _, _)}, context) ->
        truth (eval w env e)
        && hypotheses_hold w (VFact :: env) (n - 1) { sq with context }
    | _ -> unknown "no hypothesis"

let rec tuples n =
    if n = 0 then [[]]
    else List.concat_map (fun t ->
        List.map (fun k -> VNum k :: t) [1 ; 2 ; 3]) (tuples (n - 1))

(* Whether `f args env sq'` holds for all arguments of the instances with
parameters that the theorem `sq` comes from. *)
let for_all_arguments f sq =
    match sq.active.core with
    | Lambda (vs, body) when Deque.null sq.context ->
        let sq = match body.core with
            | Sequent sq -> sq
            | _ -> { context = Deque.empty ; active = body } in
        List.for_all (fun args -> f args (List.rev args) sq)
            (tuples (List.length vs))
    | _ -> f [] [] sq

let checked = ref 0 and proved = ref 0 and refuted = ref 0

let show_constants v =
    commas (List.map (fun (k, n) -> spf "#%d = %d" k n) v)

let has_values v terms =
    List.for_all (fun k -> List.mem_assoc k v) (IS.elements (constants terms))

(* Check C: a fact or a definition that an instance has made, `e` in the
model. *)
let check_fact path w nm naxs sq e =
    let params = List.concat_map snd e.comps in
    if has_values w.v (e.term :: e.hyps) then
        ignore (for_all_arguments (fun args env sq ->
            let pars = List.combine params args in
            incr checked ;
            if truth (value w.v pars e.term) <> sequent w env naxs sq then
                wrong path "%s does not have the value of the model for %s"
                    nm (show_constants w.v) ;
            if List.for_all (fun h -> truth (value w.v pars h)) e.hyps
                && not (hypotheses_hold w env naxs sq) then
                wrong path "%s has a hypothesis that its module does not \
                    assume, for %s" nm (show_constants w.v) ;
            true) sq)

let check_definition path w nm position e =
    let params = List.concat_map snd e.comps in
    if has_values w.v [e.term] then List.iter (fun args ->
        incr checked ;
        let actual = match eval_at w position, args with
            | VFun f, _ :: _ -> f args
            | x, [] -> x
            | _ -> unknown "arity" in
        if value w.v (List.combine params args) e.term <> actual then
            wrong path "%s does not have the value of the model for %s"
                nm (show_constants w.v)) (tuples (List.length params))

(* Checks A, B and C for the values `v` of the constants. `units` are the units
of the elaborated module `m`, each with its context. *)
let check_values m ~is_copy cx units whole v =
    let memo = Hashtbl.create 64 in
    let known_here cx h = match h.core with
        | Fact (e, _, _) ->
            begin match eval { v ; memo ; cx } [] e with
            | VBool b -> b
            | VFun _ -> true  (* a theorem of an instance with parameters *)
            | _ -> unknown "fact"
            end
        | _ -> true in
    let hyps cx mu = List.fold_left (fun (cx, all) h ->
        (Deque.snoc cx h, all && known_here cx h))
        (cx, true) (Module.T.hyps_of_modunit mu) |> snd in
    let model name = match SM.find_opt name m.ctx with
        | Some e when not (SS.mem name m.inherited) -> Some e
        | _ -> None in
    (* whether the assumptions hold so far; after `USE` of what is false,
    nothing is known *)
    let assumed = ref (Deque.fold_left (fun (cx, all) h ->
        (Deque.snoc cx h, all && known_here cx h)) (Deque.empty, true) cx
        |> snd) in
    let misused = ref (not !assumed) in
    let check (cx, mu) =
        let w = { v ; memo ; cx } in
        match mu.core with
        | Module.T.Axiom (_, e) -> assumed := truth (eval w [] e)
        | Module.T.Mutate _ ->
            if not (hyps cx mu) then begin
                assumed := false ;
                misused := true
            end
        | Module.T.Theorem (None, _, _, {core = Proof.T.(By _ | Steps _
                | Obvious | Error _)}, _, _) -> ()
        | Module.T.Theorem (nm, sq, naxs, _, _, _) ->
            let name = match nm with
                | Some nm -> nm.core
                | None -> "a theorem" in
            incr checked ;
            if not (for_all_arguments (fun _ env -> sequent w env 0) sq) then
                wrong m.path "%s at %s is false for %s" name
                    (Util.location ~cap:false mu) (show_constants v) ;
            begin match model name with
            | Some e when List.length e.comps > 1
                    && not (has mu M_scope.local_prop) ->
                check_fact m.path w name naxs sq e
            | _ -> ()
            end
        | Module.T.Definition ({core = Operator (nm, _)}, _, _, Export) ->
            begin match model nm.core with
            | Some e when e.kind <> Rule ->
                check_definition m.path { w with cx = whole } nm.core
                    (Deque.size cx) e
            | _ -> ()
            end
        | _ -> () in
    List.iter (fun unit -> if !assumed then check unit) units ;
    if not is_copy then begin
        let known = List.map snd m.known in
        if not (has_values v known) then unknown "constants of the model" ;
        let expected = List.for_all (holds v) known in
        if expected <> !assumed && not (expected && !misused) then
            wrong m.path "the assumptions are %b and not %b for %s"
                !assumed expected (show_constants v)
    end

let rec check_module s ~copy ~parent cx (m : Module.T.mule) =
    let path = match query m M_scope.unit_prop with
        | Some (path, 0) -> path
        | _ -> unknown "a module without identity" in
    let written = match List.find_opt (fun x -> x.path = path) s.all with
        | Some written -> written
        | None -> unknown "module %s" path in
    let is_copy = copy || path <> parent ^ m.core.name.core in
    let (whole, units) = List.fold_left (fun (cx, units) mu ->
        (Deque.append_list cx (Module.T.hyps_of_modunit mu), (cx, mu) :: units))
        (cx, []) m.core.body in
    let units = List.rev units in
    let consts = Deque.fold_left (fun set h -> match h.core with
        | Fresh _ -> IS.add (number h) set
        | _ -> set) IS.empty whole in
    if IS.cardinal consts <= max_constants then
        List.iter (check_values written ~is_copy cx units whole)
            (valuations (IS.elements consts)) ;
    List.iter (fun (cx, mu) -> match mu.core with
        | Module.T.Submod sub ->
            check_module s ~copy:is_copy ~parent:(path ^ "!") cx sub
        | _ -> ()) units

(* Whether an obligation holds, without the hidden facts. *)
let obligation_holds (sq : sequent) =
    let w = { v = [] ; memo = Hashtbl.create 1 ; cx = Deque.empty } in
    let rec check env sq =
        match Deque.front sq.context with
        | None -> truth (eval w env sq.active)
        | Some (h, context) ->
            let rest x = check (x :: env) { sq with context } in
            match h.core with
            | Fact (e, Visible, _) -> not (truth (eval w env e)) || rest VFact
            | Fact _ -> rest VFact
            | Fresh (_, _, _, Unbounded) ->
                List.for_all rest [VNum 1 ; VNum 2 ; VNum 3]
            | Fresh (_, _, _, Bounded (d, _)) ->
                List.for_all rest (elements (eval w env d))
            | Defn ({core = Operator (_, e)}, _, _, _) ->
                rest (VLazy (lazy (eval w env e)))
            | _ -> unknown "hypothesis of an obligation" in
    check [] sq

(* Check D, for the elaborated module `Main`. *)
let check_proofs s (main : Module.T.mule) lines =
    let obligations = match main.core.stage with
        | Module.T.Final final -> Array.to_list final.final_obs
        | _ -> unknown "Main is not final" in
    let consts (o : Proof.T.obligation) = Deque.fold_left (fun n h ->
        match h.core with Fresh _ -> n + 1 | _ -> n) 0 o.obl.core.context in
    let lines = Array.of_list lines in
    let is_theorem line = String.starts_with ~prefix:"THEOREM" lines.(line - 1)
    in
    let lines_of obligations = List.sort_uniq compare
        (List.map (fun (o : Proof.T.obligation) -> line_of o.obl) obligations)
        in
    (* `USE` has obligations too *)
    let obligations = List.filter (fun (o : Proof.T.obligation) ->
        match o.kind with
        | Proof.T.Ob_omitted _ -> false
        | _ -> true) obligations in
    if List.for_all (fun o -> consts o < max_constants) obligations then begin
        let failed = lines_of (List.filter
            (fun (o : Proof.T.obligation) ->
                not (obligation_holds o.obl.core)) obligations) in
        let all = lines_of obligations in
        let correct_use = List.for_all is_theorem failed in
        Array.iteri (fun i line ->
            match List.find_opt (fun t -> t.line = line) s.theorems with
            | None -> ()
            | Some t ->
                let n = i + 1 in
                if not (List.mem n all) then unknown "no obligation, line %d" n ;
                if not (List.mem n failed) then begin
                    incr proved ;
                    if correct_use && not (Lazy.force t.valid) then
                        wrong t.place "line %d is proved, but false: %s" n line
                end else if not (Lazy.force t.valid) then incr refuted) lines
    end


let text m = String.concat "\n" (List.rev m.lines) ^ "\n"

let run ~sany seed =
    let s = { random = Random.State.make [| seed ; 77 |] ; sany ; last = 0 ;
              theorems = [] ; all = [] } in
    let modules = family s in
    number_declarations modules ;
    let directory = Filename.temp_dir "tlapm-facts-" "" in
    let file m = Filename.concat directory (m.name ^ ".tla") in
    List.iter (fun m -> Out_channel.with_open_text (file m)
        (fun oc -> output_string oc (text m))) modules ;
    let main = List.find (fun m -> m.name = "Main") modules in
    let result = modctx_of_string ~content:(text main) ~filename:(file main)
        ~loader_paths:[] ~prefer_stdlib:true in
    List.iter (fun m -> Sys.remove (file m)) modules ;
    Sys.rmdir directory ;
    match result with
    | Error (_, msg) -> failwith ("refused: " ^ msg)
    | Ok (mcx, _) ->
        List.iter (fun m ->
            match Util.Coll.Sm.find_opt m.name mcx with
            | Some elaborated ->
                check_module s ~copy:false ~parent:"" Deque.empty elaborated ;
                if m == main then
                    check_proofs s elaborated (List.rev m.lines)
            | None -> ()) modules

let () =
    let argument k default = if Array.length Sys.argv > k
        then int_of_string Sys.argv.(k) else default in
    let count = argument 1 100 and seed = argument 2 1 in
    let sany = Array.length Sys.argv > 3 && Sys.argv.(3) = "sany" in
    if sany then Params.parser_backend := Params.Sany ;
    let failed = ref 0 in
    for k = seed to seed + count - 1 do
        let report msg =
            incr failed ;
            Printf.printf "family %d: %s\n%!" k msg in
        match Errors.quietly (fun () -> run ~sany k) with
        | () -> ()
        | exception Failure msg -> report msg
        | exception Unknown what -> report ("unknown: " ^ what)
    done ;
    Printf.printf "facts_test: %d families, %d facts and names checked, \
                   %d theorems proved, %d refuted, WRONG %d\n"
        count !checked !proved !refuted !failed ;
    if !failed > 0 || !checked < 10 * count || !refuted < count then exit 1
