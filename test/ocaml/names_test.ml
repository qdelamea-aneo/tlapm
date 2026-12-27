(* Random test of the meaning of names between modules: `EXTENDS`, submodules,
`INSTANCE` (named, unnamed, with parameters, of instances), `LOCAL`.

A family of modules is written as text: some files, and a module `Main` with
submodules. While the text is written, a model of the scope rules of TLA+
computes what each name means at each place: its value, a term over the
declared constants in which every definition has a number of its own. So a
name that gets the meaning of another definition gets another value.

Each module contains unnamed theorems `name = value` for the names that are
visible in it, with the proof `BY DEF` of all visible names. The family is
elaborated, and in every elaborated module, also in the copies that `EXTENDS`
makes, the two sides of these theorems must have the same value when all
definitions are expanded. A theorem `name # value` says that a constant in the
value of the name is not the one that is visible; it is checked only in its own
module. No prover is used.

The families are legal TLA+. (SANY accepts them, at most with warnings; it
rejects a few because it does not always find a submodule of a module that is
extended.) Names collide where this is legal:
- a submodule and the enclosing module after it define the same name, and
  another submodule extends the first one or instantiates it;
- two modules that are extended give a name different meanings, or declare a
  constant with the same name: the name keeps the first meaning, and the
  second constant is another one;
- an unnamed instance defines a name again, which keeps its first meaning;
- names of instances `I!D` with different `I` in different modules;
- `LOCAL` definitions and instances;
- a module that is extended or instantiated along several paths.

Usage: names_test.exe [COUNT [SEED [DIRECTORY]]]
With a directory, the families are only written there, one per subdirectory,
to be checked with the provers and with SANY. *)
open Tlapm_lib
open Tlapm_lib__
open Property
open Expr.T

module SM = Map.Make (String)
module SS = Set.Make (String)


(* The model. *)

type term =
    | Number of int
    | Const of string * int
        (* the name of a constant, and the number of its declaration *)
    | Par of int  (* a parameter of a definition or of an instance *)
    | Tup of term list
    | Eqn of term * term

(* What a name means: `I(p)!D(q)` has the components `I` and `D`, each with
the numbers of its parameters. *)
type entity = {
    comps: (string * int list) list ;
    term: term ;
    fact: bool ;  (* the name of an assumption or theorem *)
    uid: int ;  (* a definition that is visible along two paths is one *)
}

type modul = {
    name: string ;
    parent: modul option ;
    mutable lines: string list ;  (* the last one first *)
    mutable ctx: entity SM.t ;  (* the visible names *)
    mutable inherited: SS.t ;  (* those of the enclosing modules *)
    mutable exports: entity SM.t ;
    mutable consts: int SM.t ;  (* the visible constants *)
    mutable inherited_consts: SS.t ;
    mutable params: (string * int) list ;
        (* the constants that the module declares, or gets from the modules
        that it extends *)
    mutable mods: modul SM.t ;  (* the visible modules *)
    mutable submods: modul SM.t ;  (* those that the module exports *)
    mutable insts: SS.t ;  (* the names of the visible instances *)
}

type state = {
    random: Random.State.t ;
    mutable last: int ;
    mutable files: string list ;
    provers: bool ;  (* the modules are written for the provers *)
}

let fresh s = s.last <- s.last + 1 ; s.last
let below s n = Random.State.int s.random n
let chance s p = Random.State.float s.random 1. < p
let choose s xs = List.nth xs (below s (List.length xs))

let entity_name e = String.concat "!" (List.map fst e.comps)

let rec subst su = function
    | (Const _ | Par _) as t when List.mem_assoc t su -> List.assoc t su
    | Tup ts -> Tup (List.map (subst su) ts)
    | Eqn (a, b) -> Eqn (subst su a, subst su b)
    | t -> t

let rec show = function
    | Number n -> string_of_int n
    | Const (c, _) -> c
    | Tup ts -> "<<" ^ String.concat ", " (List.map show ts) ^ ">>"
    | Eqn (a, b) -> "(" ^ show a ^ " = " ^ show b ^ ")"
    | Par _ -> failwith "a parameter is left"

let rec for_all_consts f = function
    | Const (c, k) -> f c k
    | Tup ts -> List.for_all (for_all_consts f) ts
    | Eqn (a, b) -> for_all_consts f a && for_all_consts f b
    | Number _ | Par _ -> true

let rec size = function
    | Number _ | Const _ | Par _ -> 1
    | Tup ts -> List.fold_left (fun n t -> n + size t) 1 ts
    | Eqn (a, b) -> 1 + size a + size b

let names = ["D" ; "E" ; "F" ; "G" ; "H" ; "P" ; "Q" ; "R"]
let instance_names = ["I" ; "J" ; "K"]
let constant_names = ["c" ; "d" ; "e"]
let submodule_names = ["S" ; "T" ; "U" ; "V" ; "W"]

let emit m fmt = Printf.ksprintf (fun line -> m.lines <- line :: m.lines) fmt

let is_free m name =
    not (SM.mem name m.ctx || SM.mem name m.consts || SM.mem name m.mods
         || SS.mem name m.insts)

let fresh_name s m pool =
    match List.filter (is_free m) pool with
    | [] -> None
    | free -> Some (choose s free)

let number s = let n = Number (fresh s) in (show n, n)

let rec ancestors m =
    match m.parent with
    | Some p -> p.name :: ancestors p
    | None -> []

(* A reference to something visible: its text and its value. `extra` are the
parameters and `LET` definitions in scope. *)
let rec reference s m extra depth =
    let consts = List.map (fun c -> `Const c) (SM.bindings m.consts) in
    (* only small values, because the size grows exponentially otherwise *)
    let entities = List.filter_map (fun (_, e) ->
        if size e.term < 50 then Some (`Entity e) else None)
        (SM.bindings m.ctx) in
    let extras = List.map (fun x -> `Extra x) extra in
    let all = consts @ entities @ entities @ extras @ extras in
    if all = [] || depth > 1 then number s
    else match choose s all with
        | `Const (c, k) -> (c, Const (c, k))
        | `Extra x -> x
        | `Entity e -> use s m e extra depth

(* An occurrence of the entity, with arguments for its parameters. *)
and use s m e extra depth =
    let su = ref [] in
    let component (name, params) =
        let args = List.map (fun p ->
            let (text, value) = reference s m extra (depth + 1) in
            su := (Par p, value) :: !su ;
            text) params in
        if args = [] then name
        else name ^ "(" ^ String.concat ", " args ^ ")" in
    let text = String.concat "!" (List.map component e.comps) in
    (text, subst !su e.term)

let expression s m extra =
    let parts = List.init (1 + below s 2) (fun _ -> reference s m extra 0) in
    let parts = if chance s 0.7 then number s :: parts else parts in
    let bound = List.map fst extra in
    match fresh_name s m
        (List.filter (fun n -> not (List.mem n bound)) names) with
    | Some q when chance s 0.15 ->
        let (b, bt) = reference s m extra 0 in
        let (r, rt) = reference s m ((q, bt) :: extra) 0 in
        let (n, nt) = number s in
        (Printf.sprintf "LET %s == %s IN <<%s, %s, %s>>" q b n q r,
         Tup [nt ; bt ; rt])
    | _ ->
        ("<<" ^ String.concat ", " (List.map fst parts) ^ ">>",
         Tup (List.map snd parts))

(* The module gets a name of its own. *)
let define m ~local e =
    let name = entity_name e in
    m.ctx <- SM.add name e m.ctx ;
    m.inherited <- SS.remove name m.inherited ;
    if not local then m.exports <- SM.add name e m.exports

(* `EXTENDS x` in `m`, if it is legal.  Otherwise nothing changes.  A name of
`x` replaces one of an enclosing module, but not one of a module that is
extended before: a name keeps the first meaning. *)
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
            if own m.ctx m.inherited name = None then begin
                m.ctx <- SM.add name e m.ctx ;
                m.exports <- SM.add name e m.exports ;
                m.inherited <- SS.remove name m.inherited
            end) x.exports ;
        SM.iter (fun c k ->
            if not (SS.mem c x.inherited_consts)
                && own m.consts m.inherited_consts c = None then begin
                m.consts <- SM.add c k m.consts ;
                m.inherited_consts <- SS.remove c m.inherited_consts
            end) x.consts ;
        m.params <- List.sort_uniq compare (x.params @ m.params) ;
        let union = SM.union (fun _ sub _ -> Some sub) in
        m.mods <- union m.mods x.submods ;
        m.submods <- union m.submods x.submods ;
        m.insts <- SS.union m.insts x.insts
    end ;
    !legal

(* Theorems `name = value` for the visible names.  If the value contains a
constant whose name means another one in the module, then `name # value`; no
prover can prove it. *)
let checks s m =
    let visible = List.map snd (SM.bindings m.ctx) in
    let proof =
        if visible = [] then "OBVIOUS"
        else "BY DEF " ^ String.concat ", "
            (List.sort_uniq compare (List.map entity_name visible)) in
    let shuffled = List.map snd (List.sort compare
        (List.map (fun e -> (below s 1000, e.uid, e)) visible
         |> List.map (fun (k, u, e) -> ((k, u), e)))) in
    List.iteri (fun k e ->
        if k < 12 then begin
            let (text, value) = use s m e [] 1 in
            let theorem relation =
                emit m "THEOREM %s %s %s %s" text relation (show value) proof in
            if for_all_consts (fun c k -> SM.find_opt c m.consts = Some k)
                value
            then theorem "="
            else if not s.provers
                && for_all_consts (fun c _ -> SM.mem c m.consts) value
            then theorem "#"
        end) shuffled

let rec modul s ?parent ~mods name units =
    let m = match parent with
        | Some p -> {
            name ; parent ; lines = [] ; exports = SM.empty ;
            ctx = p.ctx ;
            inherited = SM.fold (fun n _ set -> SS.add n set) p.ctx SS.empty ;
            consts = p.consts ; params = [] ;
            inherited_consts =
                SM.fold (fun c _ set -> SS.add c set) p.consts SS.empty ;
            mods = p.mods ; submods = SM.empty ; insts = p.insts }
        | None -> {
            name ; parent ; lines = [] ; exports = SM.empty ;
            ctx = SM.empty ; inherited = SS.empty ;
            consts = SM.empty ; inherited_consts = SS.empty ; params = [] ;
            mods ; submods = SM.empty ;
            insts = SS.empty } in
    let candidates = List.filter
        (fun (n, _) -> not (List.mem n (ancestors m))) (SM.bindings m.mods) in
    let wanted = if candidates = [] then []
        else List.init (below s 4) (fun _ -> snd (choose s candidates)) in
    let extended = List.fold_left (fun extended x ->
        if List.memq x extended || not (extend m x) then extended
        else x :: extended) [] wanted in
    emit m "---- MODULE %s ----" name ;
    let extended = List.rev_map (fun x -> x.name) extended in
    let extended = if s.provers && parent = None then extended @ ["TLAPS"]
        else extended in
    if extended <> [] then emit m "EXTENDS %s" (String.concat ", " extended) ;
    for _ = 1 to units do unit s m done ;
    checks s m ;
    emit m "====" ;
    m

and unit s m =
    let local = chance s 0.25 in
    let prefix = if local then "LOCAL " else "" in
    match below s 100 with
    | k when k < 12 ->
        (* a constant; also one that is visible again, which keeps its
        meaning *)
        let c = choose s constant_names in
        if not (SM.mem c m.consts) then begin
            let k = fresh s in
            m.consts <- SM.add c k m.consts ;
            m.params <- (c, k) :: m.params
        end ;
        emit m "CONSTANT %s" c
    | k when k < 50 ->
        begin match fresh_name s m names with
        | None -> ()
        | Some n ->
            let param = if chance s 0.3
                then fresh_name s m (List.filter (( <> ) n) names) else None in
            let (params, extra, head) = match param with
                | Some p ->
                    let k = fresh s in
                    ([k], [(p, Par k)], Printf.sprintf "%s(%s)" n p)
                | None -> ([], [], n) in
            let (text, value) = expression s m extra in
            emit m "%s%s == %s" prefix head text ;
            define m ~local
                { comps = [(n, params)] ; term = value ; fact = false ;
                  uid = fresh s }
        end
    | k when k < 62 ->
        (* the name of an assumption or theorem stands for its statement *)
        begin match fresh_name s m names with
        | None -> ()
        | Some n ->
            let (a, ta) = expression s m [] in
            let (b, tb) = expression s m [] in
            if chance s 0.5 then emit m "ASSUME %s == (%s) = (%s)" n a b
            else emit m "THEOREM %s == (%s) = (%s) PROOF OMITTED" n a b ;
            define m ~local:false
                { comps = [(n, [])] ; term = Eqn (ta, tb) ; fact = true ;
                  uid = fresh s }
        end
    | k when k < 90 -> instance s m ~local prefix
    | _ ->
        if m.parent = None || chance s 0.3 then begin
            match List.filter
                (fun n -> is_free m n && n <> m.name
                    && not (List.mem n (ancestors m)))
                submodule_names with
            | [] -> ()
            | free ->
                let n = choose s free in
                let sub = modul s ~parent:m ~mods:SM.empty n (2 + below s 4) in
                m.lines <- List.map (fun l -> "  " ^ l) sub.lines @ m.lines ;
                m.mods <- SM.add n sub m.mods ;
                m.submods <- SM.add n sub m.submods
        end

and instance s m ~local prefix =
    let candidates = List.filter (fun (n, x) ->
        x != m && not (List.mem n (ancestors m))) (SM.bindings m.mods) in
    if candidates <> [] then begin
        let x = snd (choose s candidates) in
        let named = chance s 0.7 in
        let iname = if named then fresh_name s m instance_names else None in
        let param = match iname with
            | Some _ when chance s 0.35 -> fresh_name s m names
            | _ -> None in
        let (iparams, extra) = match param with
            | Some p -> let k = fresh s in ([k], [(p, Par k)])
            | None -> ([], []) in
        let legal = ref (not named || iname <> None) in
        (* The parameters of `x`.  One that is visible here can be left to
        the instance.  An instance cannot replace two declarations of a
        name. *)
        let su = ref [] and withs = ref [] in
        let shared = match x.parent with
            | Some p -> List.filter (fun (c, k) ->
                SM.find_opt c p.consts = Some k) x.params
            | None -> [] in
        if List.length (List.sort_uniq compare (List.map fst x.params))
            < List.length x.params then legal := false ;
        List.iter (fun (c, k) ->
            let keep = if List.mem (c, k) shared then 0.9 else 0.5 in
            match SM.find_opt c m.consts with
            | Some k' when chance s keep ->
                su := (Const (c, k), Const (c, k')) :: !su
            | _ ->
                let (text, value) = expression s m extra in
                withs := Printf.sprintf "%s <- %s" c text :: !withs ;
                su := (Const (c, k), value) :: !su) x.params ;
        let (comps, head) = match iname, param with
            | Some i, Some p -> ([(i, iparams)], Printf.sprintf "%s(%s) == " i p)
            | Some i, None -> ([(i, [])], i ^ " == ")
            | None, _ -> ([], "") in
        let entities = List.map (fun (_, (e : entity)) ->
            { comps = comps @ e.comps ; term = subst !su e.term ;
              fact = e.fact ; uid = fresh s }) (SM.bindings x.exports) in
        (* A name keeps the first meaning.  SANY takes only names of the same
        kind. *)
        let entities = List.filter (fun e ->
            match SM.find_opt (entity_name e) m.ctx with
            | Some old -> if old.fact <> e.fact then legal := false ; false
            | None ->
                if not (is_free m (entity_name e)) then legal := false ;
                true) entities in
        if iname = None && not (SS.is_empty (SS.inter x.insts m.insts))
        then legal := false ;
        if !legal then begin
            emit m "%s%sINSTANCE %s%s" prefix head x.name
                (if !withs = [] then ""
                 else " WITH " ^ String.concat ", " (List.rev !withs)) ;
            begin match iname with
            | Some i -> m.insts <- SS.add i m.insts
            | None -> m.insts <- SS.union m.insts x.insts
            end ;
            List.iter (define m ~local) entities
        end
    end

(* The modules of a family, `Main` last, each a file. *)
let family s =
    let count = 2 + below s 3 in
    s.files <- List.filteri (fun k _ -> k < count) ["A" ; "B" ; "C" ; "M"] ;
    let add files name units =
        let mods = List.fold_left (fun mods m -> SM.add m.name m mods)
            SM.empty files in
        files @ [modul s ~mods name units] in
    let files = List.fold_left (fun files name ->
        add files name (3 + below s 6)) [] s.files in
    add files "Main" (5 + below s 6)


(* What an expression of an elaborated module is when all definitions are
expanded. *)
type value =
    | VNum of string
    | VConst of string  (* the place of the declaration *)
    | VTup of value list
    | VEq of value * value
    | VFun of (value list -> value)

exception Unknown of string

let rec eval cx env e =
    match e.core with
    | Num (n, "") -> VNum n
    | Tuple es -> VTup (List.map (eval cx env) es)
    | Parens (e, _) -> eval cx env e
    | Apply ({core = Internal Builtin.Eq}, [a ; b]) ->
        VEq (eval cx env a, eval cx env b)
    | Ix n when n <= List.length env -> List.nth env (n - 1)
    | Ix n ->
        let n = n - List.length env in
        let position = Deque.size cx - n in
        begin match Deque.nth cx position with
        | Some ({core = Fresh _ | Flex _} as hyp) ->
            VConst (Util.location ~cap:false hyp)
        | Some {core = Defn ({core = Operator (_, body)}, _, _, _)} ->
            eval (Deque.first_n cx position) [] body
        | _ -> raise (Unknown "identifier")
        end
    | Lambda (vs, body) ->
        VFun (fun args ->
            if List.length args <> List.length vs then raise (Unknown "arity") ;
            eval cx (List.rev_append args env) body)
    | Apply (f, args) ->
        begin match eval cx env f with
        | VFun f -> f (List.map (eval cx env) args)
        | _ -> raise (Unknown "application")
        end
    | Let (defs, body) ->
        let env = List.fold_left (fun env df ->
            match df.core with
            | Operator (_, e) -> eval cx env e :: env
            | _ -> raise (Unknown "LET")) env defs in
        eval cx env body
    | _ -> raise (Unknown "expression")

let rec equal v w =
    match v, w with
    | VNum m, VNum n -> m = n
    | VConst p, VConst q -> p = q
    | VTup vs, VTup ws ->
        List.length vs = List.length ws && List.for_all2 equal vs ws
    | VEq (a, b), VEq (c, d) -> equal a c && equal b d
    | _ -> false


let rec show_value = function
    | VNum n -> n
    | VConst p -> "constant of " ^ p
    | VTup vs -> "<<" ^ String.concat ", " (List.map show_value vs) ^ ">>"
    | VEq (a, b) -> "(" ^ show_value a ^ " = " ^ show_value b ^ ")"
    | VFun _ -> "LAMBDA"

let wrong fmt = Printf.ksprintf failwith fmt

(* The number of theorems `l = r` and `l # r` without assumptions in the
module, whose context is `cx`, and in its submodules; the two sides must be
equal, or different.  An instance can make different constants equal, so `#`
is checked only where it is written: a copy has no proof. *)
let rec check_module cx (m : Module.T.mule) =
    let check (cx, count) mu =
        let count = match mu.core with
            | Module.T.Theorem (None,
                    {context ; active = {core = Apply (
                        {core = Internal (Builtin.Eq | Builtin.Neq as op)},
                        [l ; r])}},
                    _, prf, _, _) when Deque.null context ->
                let is_copy = match prf.core with
                    | Proof.T.Omitted _ -> true
                    | _ -> false in
                begin match eval cx [] l, eval cx [] r with
                | v, w ->
                    if op = Builtin.Neq && is_copy then count
                    else if equal v w <> (op = Builtin.Eq) then
                        wrong "module %s, %s: the name means %s, and the \
                               value is %s"
                            m.core.name.core (Util.location ~cap:false mu)
                            (show_value v) (show_value w)
                    else count + 1
                | exception Unknown what ->
                    wrong "module %s, %s: %s" m.core.name.core
                        (Util.location ~cap:false mu) what
                end
            | Module.T.Submod sub -> count + check_module cx sub
            | _ -> count in
        (Deque.append_list cx (Module.T.hyps_of_modunit mu), count) in
    snd (List.fold_left check (cx, 0) m.core.body)

let text (m : modul) = String.concat "\n" (List.rev m.lines) ^ "\n"

let write directory (m : modul) =
    Out_channel.with_open_text
        (Filename.concat directory (m.name ^ ".tla"))
        (fun oc -> output_string oc (text m))

let generate seed ~provers =
    family { random = Random.State.make [| seed |] ; last = 0 ; files = [] ;
             provers }

(* An instance replaces a constant that the instantiated submodule has in
common with the enclosing module, and the submodule uses a definition of the
enclosing module that depends on it. *)
exception Refused

(* The number of names that have been checked in the family. *)
let run seed =
    let modules = generate seed ~provers:false in
    let directory = Filename.temp_dir "tlapm-names-" "" in
    List.iter (write directory) modules ;
    let main = List.find (fun (m : modul) -> m.name = "Main") modules in
    let result = modctx_of_string ~content:(text main)
        ~filename:(Filename.concat directory "Main.tla") ~loader_paths:[]
        ~prefer_stdlib:true in
    List.iter (fun (m : modul) ->
        Sys.remove (Filename.concat directory (m.name ^ ".tla"))) modules ;
    Sys.rmdir directory ;
    match result with
    | Error (_, msg) when msg =
            {|Failure("Module.Elab.instantiated_body")|} ->
        raise Refused
    | Error (_, msg) -> wrong "refused: %s" msg
    | Ok (mcx, _) ->
        (* the files on which `Main` depends *)
        List.fold_left (fun count (m : modul) ->
            match Util.Coll.Sm.find_opt m.name mcx with
            | Some elaborated -> count + check_module Deque.empty elaborated
            | None -> count) 0 modules

let () =
    let argument k default = if Array.length Sys.argv > k
        then int_of_string Sys.argv.(k) else default in
    let count = argument 1 100 and seed = argument 2 1 in
    if Array.length Sys.argv > 3 then begin
        for k = seed to seed + count - 1 do
            let directory = Filename.concat Sys.argv.(3) (string_of_int k) in
            Sys.mkdir directory 0o755 ;
            List.iter (write directory) (generate k ~provers:true)
        done
    end else begin
        let checked = ref 0 and failed = ref 0 and refused = ref 0 in
        for k = seed to seed + count - 1 do
            match Errors.quietly (fun () -> run k) with
            | n -> checked := !checked + n
            | exception Refused -> incr refused
            | exception Failure msg ->
                incr failed ;
                Printf.printf "family %d: %s\n%!" k msg
        done ;
        Printf.printf "names_test: %d families (%d refused), %d names checked, WRONG %d\n"
            count !refused !checked !failed ;
        if !failed > 0 || !checked < 10 * count
            || !refused > count / 20 then exit 1
    end
