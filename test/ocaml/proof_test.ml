(* Random test of `Expr.Provenance`: which hypotheses of the obligations of a
proof are assumptions, and which have been proved.

A random proof is written as text. In the text, a formula shows its role: it
is `A(k)` (or `v \in S(k)`) if it is assumed, `T(k)` if it is a claim of a
theorem or step, `X(k)` in an axiom, and `C(k)` if it is an expression cited
in `BY` or `USE`; each number `k` is used once. While the text is written, the
assumptions in the scope of each `BY C(k)` are computed from the structure of
the proof, which is known to the generator. Then

- in each obligation, a hypothesis is an assumption iff its formula shows that
  role, or it is the name of a step within the proof of this step;
- the assumptions of the obligations for `BY C(k)` are those computed,
- also after the definitions have been expanded and the obligation has been
  normalized, as `Backend.Prep` does before it calls the rules.

Usage: proof_test.exe [COUNT [SEED]] *)
open Tlapm_lib
open Tlapm_lib__
open Property
open Expr.T
open Proof.T


type state = {
    random: Random.State.t ;
    text: Buffer.t ;
    mutable last: int ;  (* the last number used *)
    mutable leaves: (int * int list) list ;
        (* the numbers of the cited expressions, with those of the
        assumptions in scope *)
}

(* What holds at some place of a proof. *)
type scope = {
    level: int ;
    assumed: int list ;
    names: string list ;  (* that can be cited *)
}

type goal =
    | Claim
    | Implication  (* `HAVE` applies *)
    | Universal  (* `TAKE` applies *)


let fresh s = s.last <- s.last + 1 ; s.last
let below s n = Random.State.int s.random n
let emit s fmt = Printf.bprintf s.text fmt

let indentation scope = String.make (2 * scope.level) ' '

let formula s = function
    | Claim -> Printf.sprintf "T(%d)" (fresh s)
    | Implication ->
        let (a, b) = (fresh s, fresh s) in
        Printf.sprintf "(P(%d) => T(%d))" a b
    | Universal ->
        let (a, b) = (fresh s, fresh s) in
        Printf.sprintf "(\\A w \\in S(%d) : T(%d))" a b

let random_goal s =
    match below s 5 with 0 -> Implication | 1 -> Universal | _ -> Claim

(* `ASSUME ... PROVE`: the text, the numbers of the assumptions, the goal *)
let assertion s =
    let goal = random_goal s in
    let assumption _ =
        let k = fresh s in
        match below s 4 with
        | 0 -> (Printf.sprintf "NEW v%d \\in S(%d)" k k, [k])
        | 1 -> (Printf.sprintf "NEW v%d" k, [])
        | _ -> (Printf.sprintf "A(%d)" k, [k]) in
    let assumptions = List.init (below s 3) assumption in
    let text = match assumptions with
        | [] -> formula s goal
        | _ ->
            Printf.sprintf "ASSUME %s PROVE %s"
                (String.concat ", " (List.map fst assumptions))
                (formula s goal) in
    (text, List.concat_map snd assumptions, goal)

(* An expression to cite in `scope`. *)
let cited s scope =
    let k = fresh s in
    s.leaves <- (k, scope.assumed) :: s.leaves ;
    Printf.sprintf "C(%d)" k

let facts s scope =
    let names = List.filter (fun _ -> below s 3 = 0) scope.names in
    let facts = names @ [cited s scope] in
    String.concat ", " (if below s 2 = 0 then facts else List.rev facts)

let rec proof s scope goal =
    if scope.level >= 3 || below s 3 = 0 then
        emit s "%s  %s\n" (indentation scope) (match below s 6 with
            | 0 -> "OBVIOUS"
            | 1 -> "OMITTED"
            | _ -> "BY " ^ facts s scope)
    else begin
        let scope = {scope with level = scope.level + 1} in
        steps s scope goal (1 + below s 4)
    end

and steps s scope goal count =
    let start = Printf.sprintf "%s<%d>" (indentation scope) scope.level in
    if count = 0 then begin
        emit s "%s QED\n" start ;
        proof s scope goal
    end else begin
        let assume scope numbers = {scope with
            assumed = numbers @ scope.assumed} in
        (* the name of the step, how to cite it, and the scope with it *)
        let label () =
            if below s 4 = 0 then ("", scope, scope) else begin
                let label = Printf.sprintf "s%d" (fresh s) in
                let name = Printf.sprintf "<%d>%s" scope.level label in
                let named = {scope with names = name :: scope.names} in
                (label ^ ".", named, named)
            end in
        let (scope, goal) = match below s 10 with
            | 0 | 1 | 2 ->
                let (label, inside, after) = label () in
                let (text, numbers, claim) = assertion s in
                emit s "%s%s %s\n" start label text ;
                proof s (assume inside numbers) claim ;
                (after, goal)
            | 3 ->
                let (label, inside, after) = label () in
                let k = fresh s in
                emit s "%s%s CASE A(%d)\n" start label k ;
                proof s (assume inside [k]) goal ;
                (after, goal)
            | 4 ->
                let (label, inside, after) = label () in
                let (text, numbers, claim) = assertion s in
                emit s "%s%s SUFFICES %s\n" start label text ;
                proof s inside goal ;
                (assume after numbers, claim)
            | 5 ->
                let (label, inside, after) = label () in
                let (domain, k) = (fresh s, fresh s) in
                emit s "%s%s PICK v%d \\in S(%d) : A(%d)\n" start label
                    k domain k ;
                proof s inside Claim ;
                (assume after [domain; k], goal)
            | 6 when goal = Implication ->
                let k = fresh s in
                emit s "%s HAVE A(%d)\n" start k ;
                (assume scope [k], Claim)
            | 6 when goal = Universal ->
                let k = fresh s in
                emit s "%s TAKE v%d \\in S(%d)\n" start k k ;
                (assume scope [k], Claim)
            | 7 ->
                emit s "%s HIDE DEF D\n" start ;
                (scope, goal)
            | 8 ->
                emit s "%s DEFINE E%d(a) == T(a)\n" start (fresh s) ;
                (scope, goal)
            | _ ->
                emit s "%s USE %s\n" start (facts s scope) ;
                (scope, goal) in
        steps s scope goal (count - 1)
    end

let theorems s names count =
    let theorem names _ =
        let name = Printf.sprintf "N%d" (fresh s) in
        let (text, numbers, goal) = assertion s in
        let named = below s 3 > 0 in
        emit s "THEOREM %s%s\n" (if named then name ^ " == " else "") text ;
        proof s {level = 0 ; assumed = numbers ; names} goal ;
        if below s 3 = 0 then
            emit s "USE C(%d)\n" (fresh s) ;
        if named then name :: names else names in
    List.fold_left theorem names (List.init count Fun.id)

let constants = "CONSTANTS A(_), T(_), C(_), P(_), X(_), S(_)\n"
let declarations = constants ^ "D == T(0)\n"

let specification random =
    let s = {random ; text = Buffer.create 1000 ; last = 0 ; leaves = []} in
    (* SANY rejects a submodule that declares a name again *)
    let first = !Params.parser_backend = Sany in
    emit s "---- MODULE Outer ----\n%s---- MODULE Inner ----\n"
        (if first then "" else constants) ;
    emit s "%sCONSTANT c\nASSUME Q == X(%d)\nASSUME X(%d)\n" declarations (fresh s) (fresh s) ;
    let inner = theorems s ["Q"] (below s 3) in
    let parametrised = below s 2 = 0 in
    emit s "====\n%sI%s == INSTANCE Inner WITH c <- %s\nD == T(0)\n"
        (if first then constants else "")
        (if parametrised then "(b)" else "") (if parametrised then "b" else "0") ;
    let instance name =
        (if parametrised then "I(1)!" else "I!") ^ name in
    emit s "AXIOM N == X(%d)\nAXIOM X(%d)\n" (fresh s) (fresh s) ;
    ignore (theorems s ("N" :: List.map instance inner) (1 + below s 2)) ;
    emit s "====\n" ;
    (Buffer.contents s.text, s.leaves)


(* {2 The obligations} *)

exception Wrong of string

let wrong fmt = Printf.ksprintf (fun msg -> raise (Wrong msg)) fmt

(* The operator and the number of a formula that shows a role. *)
let role cx e =
    match e.core with
    | Apply ({core = Ix n}, [{core = Num (k, "")}]) ->
        begin match (get_val_from_id cx n).core with
        | Fresh (name, _, _, _) -> Some (name.core, int_of_string k)
        | _ -> None
        end
    | _ -> None

let rec expected cx e =
    match role cx e with
    | Some ("A", _) -> `Assumption
    | Some (("T" | "C" | "X"), _) -> `Proved
    | Some _ -> `Unknown
    | None ->
        match e.core with
        | Ix n | Apply ({core = Ix n}, _) ->
            begin match (get_val_from_id cx n).core with
            | Defn ({core = Operator (_, {core = Lambda _ | Sequent _})}, _, _, _)
                -> `Proved
            | Defn ({core = Operator (_, e)}, _, _, _) ->
                (* a definition or the name of a claim *)
                begin match role (cx_front cx n) e with
                | Some ("A", _) -> wrong "an assumption has a name"
                | _ -> expected (cx_front cx n) e
                end
            | _ -> `Unknown
            end
        | List (Refs, _) ->
            (* a step within its proof stands for its assumptions *)
            `Assumption
        | Internal Builtin.TRUE -> `Any
        | Lambda _ | Sequent _ | Quant _ | Apply _ -> `Proved
        | _ -> `Unknown

(* The numbers of the assumptions. *)
let assumed hyps =
    let number {Expr.Provenance.cx ; formula ; _} =
        match role cx formula, formula.core with
        | Some (_, k), _ -> Some k
        | None, Apply ({core = Internal Builtin.Mem}, [_; dom]) ->
            Option.map snd (role cx dom)
        | None, _ -> None in
    List.filter_map number (Expr.Provenance.assumptions hyps)

let prepared ob =
    let ob = Prep.expand_defs ob in
    match (Expr.Elab.normalize Deque.empty
            (Sequent ob.obl.core @@ ob.obl)).core with
    | Sequent sq -> {ob with obl = {ob.obl with core = sq}}
    | _ -> wrong "not a sequent"

let check leaves ob =
    let sq = ob.obl.core in
    let show e cx =
        Format.asprintf "%a" (Expr.Fmt.pp_print_expr (cx, Ctx.dot)) e in
    let hypothesis cx h =
        begin match h.core with
        | Fact (e, _, _) ->
            let derived = Expr.Provenance.is_derived h in
            begin match expected cx e with
            | `Assumption when derived -> wrong "marked: %s" (show e cx)
            | `Proved when not derived -> wrong "not marked: %s" (show e cx)
            | `Unknown -> wrong "unexpected fact: %s" (show e cx)
            | _ -> ()
            end
        | _ -> ()
        end ;
        Deque.snoc cx h in
    let cx = match Deque.fold_left hypothesis Deque.empty sq.context with
        | cx -> cx
        | exception Wrong msg ->
            wrong "%s\n%s" msg (Format.asprintf "%a"
                (fun ff sq -> ignore (Expr.Fmt.pp_print_sequent
                    (Deque.empty, Ctx.dot) ff sq)) sq) in
    match role cx sq.active with
    | Some ("C", k) when List.mem_assoc k leaves ->
        let sorted = List.sort compare in
        let show ks = String.concat " " (List.map string_of_int ks) in
        let (found, known) =
            (sorted (assumed sq.context), sorted (List.assoc k leaves)) in
        if found <> known then
            wrong "C(%d): assumptions %s instead of %s" k (show found)
                (show known) ;
        1
    | _ -> 0

let run random =
    let (content, leaves) = specification random in
    let obligations () =
        match modctx_of_string ~content ~filename:"Outer.tla" ~loader_paths:[]
                ~prefer_stdlib:true with
        | Ok (_, {core = {stage = Module.T.Final fin}}) ->
            (* the obligation of an omitted proof is not sent to a prover *)
            List.filter (fun ob -> match ob.kind with
                | Ob_omitted _ -> false
                | Ob_main | Ob_support | Ob_error _ -> true)
                (Array.to_list fin.final_obs)
        | Ok _ -> wrong "no obligations"
        | Error (_, msg) -> wrong "%s" msg in
    match
        let obs = obligations () in
        let visited = List.fold_left (fun n ob ->
            ignore (check leaves (prepared ob)) ;
            n + check leaves ob) 0 obs in
        if visited < List.length leaves then
            wrong "%d of %d citations have an obligation" visited
                (List.length leaves) ;
        (List.length obs, visited)
    with
    | result -> result
    | exception Wrong msg ->
        Printf.printf "WRONG %s\n%s\n%!" msg content ;
        exit 1


let () =
    let arg k default =
        if Array.length Sys.argv > k then int_of_string Sys.argv.(k)
        else default in
    let count = arg 1 300 and seed = arg 2 1 in
    let (obs, leaves) = List.fold_left (fun (obs, leaves) k ->
        let (n, visited) = run (Random.State.make [| seed; k |]) in
        (obs + n, leaves + visited)) (0, 0) (List.init count Fun.id) in
    Printf.printf "%d proofs, %d obligations, %d citations: ok\n" count obs
        leaves
