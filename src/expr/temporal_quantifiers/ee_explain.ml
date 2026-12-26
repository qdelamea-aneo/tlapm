(* Why a rule for the temporal quantifiers does not apply. See the
   interface. *)
module C = Ee_checker.Ee_checker
module T = Ee_translate
module P = Ee_print
open C

let sprintf = Printf.sprintf

(* A formula inside a sentence is put between these marks; [layout] writes it
   on lines of its own. *)
let opening = '\001' and closing = '\002'
let quote s = sprintf "%c%s%c" opening s closing
let formula pr ?xs f = quote (P.term pr ?xs f)
let hypothesis pr p = quote (P.hypothesis pr p)

let layout (msg : string) : string =
  let b = Buffer.create (2 * String.length msg) in
  let n = String.length msg in
  let char i = if i < n then msg.[i] else ' ' in
  let rec go i inside =
    if i < n then
      let c = msg.[i] in
      if (c = ' ' || c = '\n') && char (i + 1) = opening then go (i + 1) inside
      else if c = opening then (Buffer.add_string b "\n    "; go (i + 1) true)
      else if c = closing then begin
        let next = char (i + 1) in
        let i = if String.contains ":,.;" next then begin
            Buffer.add_char b next; i + 1
          end else i in
        if i + 1 < n && char (i + 1) <> '\n' then Buffer.add_char b '\n';
        go (if char (i + 1) = ' ' then i + 2 else i + 1) false
      end
      else begin
        Buffer.add_char b c;
        if c = '\n' && inside then Buffer.add_string b "    ";
        go (i + 1) inside
      end
  in
  go 0 false;
  Buffer.contents b

let int = Ee_search.int
let nat = T.nat

let at_most n e = int (level e) <= n
let names xs = List.map (fun (x : Util.hint) -> x.core) xs

let join (reasons : string list) : string =
  match reasons with [reason] -> reason | _ ->
  let n = List.length reasons in
  let shown = List.filteri (fun i _ -> i < 6) reasons in
  String.concat "\n"
    (List.map (fun r -> "- " ^ r) shown @ if n > 6 then ["- ..."] else [])


(****************************************************************************)
(* Formulas                                                                 *)
(****************************************************************************)

let parts : tm -> tm list = function
  | TVar _ | TRigid _ | TParam _ | TBool _ -> []
  | TOp (_, es) -> es
  | TBind (_, _, ds, b) -> ds @ [b]
  | TNot a | TPrime a | TEnabled a | TBox a | TEE a -> [a]
  | TEq (a, b) | TAnd (a, b) | TOr (a, b) | TImp (a, b) | TSquare (a, b) ->
      [a ; b]

let rec not_si pr (f : tm) : string option =
  if si f then None else Some
    (if at_most 2 f then "it is an action-level formula" else
     match f with
     | TParam (_, _, p) ->
         sprintf "the TEMPORAL parameter %s stands for an arbitrary formula"
           (P.name pr (int p))
     | TBox a when at_most 2 a ->
         "[] or <> is applied to an action-level formula that is not of the \
          form [A]_v, or <<A>>_v"
     | _ ->
         match List.find_opt (fun a -> not (si a)) (parts f) with
         | Some a when at_most 2 a ->
             "an action-level expression occurs next to a temporal formula"
         | Some a -> Option.value (not_si pr a) ~default:"of its form"
         | None -> "of its form")

(* [vs]: the variables bound around the formula *)
let not_wf pr (f : tm) : string option =
  let rec reason vs d f =
    if wf (nat d) f then None else
      match f with
      | TParam (_, _, p) ->
          Some (sprintf "it mentions the parameter %s, which is not a \
                         constant, and could mention the bound variables"
                  (P.name pr (int p)))
      | TEE b when not (si b) ->
          Some (sprintf "the body of the temporal quantifier %s is not \
                         invariant under stuttering: %s"
                  (formula pr ~xs:vs f)
                  (Option.value (not_si pr b) ~default:"of its form"))
      | TEE b -> reason (vs @ P.bound pr 1 f) (d + 1) b
      | _ -> List.find_map (reason vs d) (parts f)
  in
  reason [] 0 f


(****************************************************************************)
(* Assumptions                                                              *)
(****************************************************************************)

(* What is wrong with the assumptions of the context; [stutter]: they must
   be invariant under stuttering. *)
let bad_context pr ~stutter (v : T.t) : string list =
  let assumption p usable what =
    let kind = if usable then "usable" else "hidden" in
    match v.context.(p).core with
    | E_t.Fact _ ->
        sprintf "the context contains the %s assumption %s %s.  (A fact proved \
                 in the current proof, or a theorem, would be accepted; an \
                 assumption is not, because it is known only for the current \
                 behavior.)" kind (hypothesis pr p) what
    | _ ->
        sprintf "the domain %s of the declaration of %s in the context is an \
                 assumption %s" (hypothesis pr p) (P.name pr p) what
  in
  let reason p : T.content -> string option = function
    | Unknown_assumption {usable ; reason} ->
        Some (assumption p usable ("which cannot be analysed: " ^ reason))
    | Assumption {usable ; formula} ->
        begin match not_wf pr formula with
          | Some why ->
              Some (assumption p usable ("which is not well formed: " ^ why))
          | None when stutter ->
              Option.map (fun why -> assumption p usable
                  ("which is not invariant under stuttering: " ^ why))
                (not_si pr formula)
          | None -> None
        end
    | Nothing | Proved _ | Omitted _ -> None
  in
  List.filter_map Fun.id (Array.to_list (Array.mapi reason v.contents))

let bad_formula pr ~stutter what (f : tm) : string option =
  let say kind why = sprintf "%s %s is not %s: %s" what (formula pr f) kind why in
  match not_wf pr f with
  | Some why -> Some (say "well formed" why)
  | None when stutter ->
      Option.map (say "invariant under stuttering") (not_si pr f)
  | None -> None


(****************************************************************************)
(* Facts that declare variables                                             *)
(****************************************************************************)

(* The readings of a formula, starting with the natural one: `A => B` is
   split, but `~F` is not when it stands for another operator. *)
let ordered (rs : (tm list * tm) list) : (tm list * tm) list =
  let is_split_operator (_, f) = match f with
    | TNot (TEq _ | TBox _ | TEE (TNot _)) -> true
    | _ -> false in
  match List.partition is_split_operator rs with
  | ([], _) -> List.rev rs
  | (natural, others) -> natural @ List.rev others

type sequent = {
  position : int ;
  xs : Util.hint list ;
  leading : tm list ;
  readings : (tm list * tm) list ;
}

(* the proved facts that declare variables, and why others are not used *)
let sequent_facts pr (v : T.t) : sequent list * string list =
  let note p why =
    Either.Right (sprintf "the fact %s cannot be used: %s" (hypothesis pr p) why) in
  let of_content p : T.content -> (sequent, string) Either.t option = function
    | Proved (_, xs, (Derived (ps, k, _, _) as h)) when int k > 0 ->
        let readings =
          ordered (List.map (fun (_, (_, r)) -> r) (sequents [h])) in
        Some (Left { position = p ; xs ;
                     leading = List.concat_map conjuncts ps ; readings })
    | Proved _ when P.is_sequent pr p ->
        Some (note p "it does not declare variables (NEW VARIABLE)")
    | Omitted (_, Some why) -> Some (note p why)
    | Assumption {usable = true} | Unknown_assumption {usable = true}
      when P.is_sequent pr p ->
        Some (note p "it is an assumption, not a proved step or a theorem")
    | Nothing | Proved _ | Omitted _ | Assumption _ | Unknown_assumption _ -> None
  in
  List.partition_map Fun.id
    (List.filter_map Fun.id
       (Array.to_list (Array.mapi of_content v.contents)))

let missing_leading pr av s =
  Option.map begin fun p ->
    sprintf "its hypothesis %s, which comes before the declaration of its \
             variables, is not a usable fact (or goal antecedent): cite the \
             fact that provides it (for a lemma of an instantiated module, \
             the assumption of that module)" (formula pr p)
  end (List.find_opt (fun p -> not (among p av)) s.leading)

(* the body of a quantifier for [k] variables *)
let body strip k (g : tm) : tm option = strip (nat k) g

(* the number of quantifiers in front of a formula *)
let binders strip (g : tm) : int =
  let rec go k = match body strip (k + 1) g with
    | Some _ -> go (k + 1)
    | None -> k in
  go 0

(* Compares a fact with the body [f] of the goal, for the rules AAIntro and
   EEIntro. [other hs] tells what is wrong with the hypotheses that are
   neither available nor antecedents of the body. *)
let match_body pr av s k (f : tm) other : string option =
  if List.length s.xs <> k then
    Some (sprintf "it declares %d variable(s), the goal binds %d"
            (List.length s.xs) k)
  else
    let bodies = ordered (readings f) in
    let pairs = List.concat_map (fun (hs, c) ->
      List.map (fun (fs, d) -> ((hs, c), (fs, d))) bodies) s.readings in
    let try_pair ((hs, c), (fs, d)) =
      if not (same c d) then
        Some (sprintf "its conclusion %s is not the body %s of the goal"
                (formula pr ~xs:s.xs c) (formula pr ~xs:s.xs d))
      else match missing_leading pr av s with
        | Some _ as why -> why
        | None ->
            other (List.filter
              (fun h -> not (among h fs || outside av (nat k) h)) hs)
    in
    let equal = List.filter (fun ((_, c), (_, d)) -> same c d) pairs in
    let reasons = List.map try_pair (if equal = [] then pairs else equal) in
    if List.mem None reasons then None else List.hd reasons

(* The facts that fail, with the reasons, unless one of them does not. *)
let all_fail pr sequents reason : string list option =
  let say s why = sprintf "with the fact %s: %s" (hypothesis pr s.position) why in
  let reasons = List.map (fun s -> Option.map (say s) (reason s)) sequents in
  if List.mem None reasons then None else Some (List.filter_map Fun.id reasons)

let not_a_fact = "nor a usable fact (or goal antecedent) that does not mention \
                  the variables of the fact"


(****************************************************************************)
(* Witnesses                                                                *)
(****************************************************************************)

let show_witnesses pr xs es =
  String.concat ", "
    (List.map2 (fun x e -> sprintf "%s <- %s" x (P.term pr e)) (names xs) es)

(* why the witnesses [es] have no instance *)
let bad_witness pr xs es =
  match List.find_opt (fun (_, e) -> not (at_most 1 e))
      (List.combine (names xs) es) with
  | Some (x, e) ->
      sprintf "the witness %s <- %s must be a state function (no primes, no \
               temporal operators)" x (P.term pr e)
  | None ->
      sprintf "with %s, the instance of the formula is not known to have the \
               intended meaning: a bound variable is primed inside an ENABLED \
               formula (maybe the one of WF or SF).  Its witness must then be \
               a declared variable whose primed value does not occur in that \
               ENABLED formula; name another witness with a fact ASSUME NEW \
               VARIABLE x PROVE [](x = t) => F" (show_witnesses pr xs es)

(* the first way to match [pats] with [facts], if any *)
let matching k pats facts : tm list option =
  try Ee_search.search k pats facts (fun s -> Some (Ee_search.to_list s))
  with Ee_search.Gave_up -> None


(****************************************************************************)
(* The rules                                                                *)
(****************************************************************************)

let not_quantified pr g q =
  sprintf "the goal %s is not of the form %s x : F (possibly after an \
           implication A => ...)" (formula pr g) q

let eeintro_direct pr ~gave_up hyps notes (ants, g) : string =
  match bad_formula pr ~stutter:false "the goal" g with
  | Some why -> why
  | None when gave_up ->
      sprintf "the search for witness variables was given up after %d \
               attempts: too many facts have the form of a conjunct of the \
               goal.  Cite fewer facts, or name the witness with a fact \
               ASSUME NEW VARIABLE x PROVE [](x = t) => F" Ee_search.max_attempts
  | None ->
      let k = binders ee_body g in
      let xs = P.bound pr k g in
      let rules =
        "every conjunct of the body is a usable fact or a goal antecedent (or \
         the conclusion of a usable implication whose antecedents are)" in
      let why = match Ee_search.closest hyps ants g with
        | Some (es, c :: _) ->
            sprintf "no declared variable or other state function was found \
                     that can replace each bound variable so that %s; for \
                     instance, with %s the conjunct %s is not among them"
              rules (show_witnesses pr xs es) (formula pr c)
        | Some (es, []) ->
            sprintf "internal error: the witnesses %s are not accepted"
              (show_witnesses pr xs es)
        | None ->
            match body ee_body k g with
            | Some f ->
                begin match matching k (conjuncts f) (available hyps ants) with
                  | Some es when ee_instance es g = None ->
                      bad_witness pr xs es
                  | _ ->
                      sprintf "no declared variable or other state function \
                               was found that can replace each bound variable \
                               so that %s" rules
                end
            | None -> not_quantified pr g "\\EE"
      in
      String.concat "\n" (why :: List.map (fun n -> "- " ^ n) notes)

let eeintro_from pr v hyps sequents (ants, g) : string list =
  let k = binders ee_body g in
  let f = Option.get (body ee_body k g) in
  let av = available hyps ants in
  let reason s =
    let equations = Array.make k [] in
    let is_equation = function
      | TBox (TEq (a, b)) ->
          let name x t = match x with
            | TVar i when int i < k ->
                begin match Ee_search.lower k 0 t with
                  | t ->
                      let i = int i in
                      if not (List.exists (same t) equations.(i)) then
                        equations.(i) <- t :: equations.(i);
                      true
                  | exception Ee_search.No -> false
                end
            | _ -> false in
          name a b || name b a
      | _ -> false in
    let show = formula pr ~xs:s.xs in
    match_body pr av s k f begin fun hs ->
      match List.filter (fun h -> not (is_equation h)) hs with
      | h :: _ ->
          Some (sprintf "its hypothesis %s is neither of the form [](x = t), \
                         with x a variable declared by the fact and t an \
                         expression that does not mention these variables, \
                         nor an antecedent of the body of the goal, %s"
                  (show h) not_a_fact)
      | [] ->
          let bad i x =
            match equations.(k - 1 - i) with
            | [t] when at_most 1 t -> None
            | [t] ->
                Some (sprintf "the witness for %s, %s must be a state function \
                               (no primes, no temporal operators)" x (formula pr t))
            | _ ->
                Some (sprintf "there must be exactly one hypothesis [](%s = t) \
                               for the variable %s" x x) in
          List.find_map Fun.id (List.mapi bad (names s.xs))
    end
  in
  match all_fail pr sequents reason with
  | Some reasons -> reasons
  | None -> bad_context pr ~stutter:false v

let eeintro pr ~gave_up v hyps (sequents, notes) rs : string =
  let (ants, g) = List.hd rs in
  if binders ee_body g = 0 then not_quantified pr g "\\EE" else
    let form = "ASSUME NEW VARIABLE x PROVE [](x = t) => F(x)" in
    let direct = eeintro_direct pr ~gave_up hyps notes (ants, g) in
    if sequents = [] then
      sprintf "%s\n(There is no usable proved fact of the form %s that names \
               the witness.)" direct form
    else
      sprintf "neither form of the rule applies.\n\
               With the facts F(t) for the witnesses:\n%s\n\
               With a fact %s:\n%s" direct form
        (join (eeintro_from pr v hyps sequents (ants, g)))

(* For EEElim and AAIntro: the conditions on the context. *)
let stuttering pr v ants : string list =
  List.filter_map (bad_formula pr ~stutter:true "the goal antecedent") ants
  @ bad_context pr ~stutter:true v

(* [reasons r] for the reading [r] of the goal: [Error] if the facts do not
   match, [Ok] with the other conditions that fail *)
let first_match rs reasons : string =
  let results = List.map reasons rs in
  match List.find_map Result.to_option results with
  | Some conditions -> join conditions
  | None ->
      match results with
      | Error why :: _ -> why
      | _ -> ""

let eeelim pr v hyps (sequents, notes) rs : string =
  first_match rs begin fun (ants, g) ->
    let av = available hyps ants in
    let quantified = List.filter (fun a -> binders ee_body a > 0) av in
    if quantified = [] then
      Error "there is no usable fact (or goal antecedent) of the form \
             \\EE x : F, or B => \\EE x : F with B usable"
    else if sequents = [] then
      Error (String.concat "\n"
        ("there is no usable proved fact of the form ASSUME NEW VARIABLE x, F \
          PROVE G (or ASSUME NEW VARIABLE x PROVE F => G)"
         :: List.map (fun n -> "- " ^ n) notes))
    else
      let reason a s (hs, c) =
        let k = List.length s.xs in
        let arity = Some (sprintf "the fact declares %d variable(s), the \
                                   quantifier binds %d" k (binders ee_body a)) in
        match body ee_body k a with
        | None -> arity
        | Some f ->
            if not (same c (lifts (nat k) g)) then
              match Ee_search.lower k 0 c with
              | c ->
                  Some (sprintf "the conclusion %s of the fact is not the goal %s"
                          (formula pr c) (formula pr g))
              | exception Ee_search.No ->
                  Some (sprintf "the conclusion %s of the fact mentions its \
                                 variables" (formula pr ~xs:s.xs c))
            else match missing_leading pr av s with
              | Some _ as why -> why
              | None ->
                  let fs = conjuncts f in
                  let ok h = among h fs || outside av (nat k) h in
                  match List.find_opt (fun h -> not (ok h)) hs with
                  | Some _ when binders ee_body a <> k -> arity
                  | Some h ->
                      Some (sprintf "the hypothesis %s of the fact is neither \
                                     a conjunct of the body of the quantified \
                                     formula %s" (formula pr ~xs:s.xs h) not_a_fact)
                  | None ->
                      bad_formula pr ~stutter:false "the fact" a
      in
      let pair a s =
        let reasons = List.map (reason a s) s.readings in
        if List.mem None reasons then None
        else Option.map (sprintf "with %s and the fact %s: %s"
                (formula pr a) (hypothesis pr s.position)) (List.hd reasons) in
      let results =
        List.concat_map (fun a -> List.map (pair a) sequents) quantified in
      if List.mem None results then
        Ok (Option.to_list (bad_formula pr ~stutter:true "the goal" g)
            @ stuttering pr v ants)
      else Error (join (List.filter_map Fun.id results @ notes))
  end

let aaintro pr v hyps (sequents, notes) rs : string =
  first_match rs begin fun (ants, g) ->
    let k = binders aa_body g in
    if k = 0 then Error (not_quantified pr g "\\AA")
    else if sequents = [] then
      Error (String.concat "\n"
        ("there is no usable proved fact of the form ASSUME NEW VARIABLE x \
          PROVE F" :: List.map (fun n -> "- " ^ n) notes))
    else
      let av = available hyps ants in
      let f = Option.get (body aa_body k g) in
      let reason s =
        match_body pr av s k f (function
          | [] -> None
          | h :: _ ->
              Some (sprintf "its hypothesis %s is neither an antecedent of the \
                             body of the goal %s" (formula pr ~xs:s.xs h) not_a_fact)) in
      match all_fail pr sequents reason with
      | Some reasons -> Error (join (reasons @ notes))
      | None ->
          Ok (Option.to_list (bad_formula pr ~stutter:false "the goal" g)
              @ stuttering pr v ants)
  end

let aaelim pr ~gave_up hyps rs : string =
  if gave_up then
    sprintf "the search for witness variables was given up after %d attempts: \
             cite fewer facts" Ee_search.max_attempts
  else
    first_match rs begin fun (ants, g) ->
      let quantified =
        List.filter (fun a -> binders aa_body a > 0) (available hyps ants) in
      if quantified = [] then
        Error "there is no usable fact of the form \\AA x : F, or B => \\AA x : \
               F with B usable"
      else
        let reason a =
          let k = binders aa_body a in
          let xs = P.bound pr k a in
          match matching k (Option.to_list (body aa_body k a)) [g] with
          | Some es when aa_instance es a = None -> bad_witness pr xs es
          | Some es when not (wf (nat 0) a)
                      && Option.fold ~none:false ~some:(fun f -> same (regroup f) (regroup g))
                           (aa_instance es a) ->
              Option.value (bad_formula pr ~stutter:false "the fact" a) ~default:""
          | _ ->
              sprintf "the goal %s is not an instance of the body of %s, with \
                       a state function (for example a declared variable) for \
                       each bound variable" (formula pr g) (formula pr a) in
        Error (join (List.map reason quantified))
    end

let axiom name text pr goal : string =
  sprintf "the goal %s is not the formula %s, which is\n%s\n(definitions are \
           expanded, and names of bound variables do not matter)"
    (formula pr goal) name text

let trace = "\\AA v : \\EE h, t :\n\
  \   /\\ h = 0\n\
  \   /\\ [][v' # v /\\ h' = h + 1 /\\ t' = t]_<<h, t, v>>\n\
  \   /\\ [](v = t[h])"

let insert = "\\AA v, k : [](k \\in Nat \\ {0}) => \\EE s :\n\
  \   /\\ s = k\n\
  \   /\\ [][IF s = 0 THEN s' = k' ELSE v' = v /\\ s' = s - 1]_<<s, v>>\n\
  \   /\\ []<><<s = 0>>_s"

let refusal (rq : Ee_search.request) ~gave_up (v : T.t) : string =
  let pr = P.make v in
  let Obligation (hyps, goal) = T.obligation v in
  let rs = ordered (readings goal) in
  layout @@ match rq with
  | EEIntro -> eeintro pr ~gave_up v hyps (sequent_facts pr v) rs
  | EEElim -> eeelim pr v hyps (sequent_facts pr v) rs
  | AAIntro -> aaintro pr v hyps (sequent_facts pr v) rs
  | AAElim -> aaelim pr ~gave_up hyps rs
  | Trace -> axiom "TRACE" trace pr goal
  | Insert -> axiom "INSERT" insert pr goal

let acceptance (v : T.t) (r : rule) : string =
  let pr = P.make v in
  let witnesses es = String.concat ", " (List.map (P.term pr) es) in
  match r with
  | EEIntro es -> "witness " ^ witnesses es
  | EEIntroFrom es -> "witness " ^ witnesses es ^ ", named by a fact"
  | AAElim es -> "instance for " ^ witnesses es
  | EEElim | AAIntro -> "a usable fact matches"
  | TraceAxiom -> "the formula TRACE"
  | InsertAxiom -> "the formula INSERT"
