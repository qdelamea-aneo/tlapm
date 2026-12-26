(* The proof rules for the temporal quantifiers `\EE` and `\AA`. See the
   interface. *)
open E_t
open Property

module C = Ee_checker.Ee_checker

type verdict =
  | Accepted of string
  | Refused of string

let request : Method.tquant_rule -> Ee_search.request option = function
  | EEIntro -> Some EEIntro
  | EEElim -> Some EEElim
  | AAIntro -> Some AAIntro
  | AAElim -> Some AAElim
  | EETrace -> Some Trace
  | EEInsert -> Some Insert
  | EEHistory | EEClock | EEPace | EEProphecy -> None

let kernel_rule (rq : Ee_search.request) (sq : sequent) : verdict =
  let view = Ee_translate.view sq in
  let obligation = Ee_translate.obligation view in
  let (certificate, gave_up) =
    try (Ee_search.find rq obligation, false)
    with Ee_search.Gave_up -> (None, true) in
  match certificate with
  | Some rule when C.check rule obligation ->
      Accepted (Ee_explain.acceptance view rule)
  | Some _ | None ->
      Refused (Ee_explain.refusal rq ~gave_up view)

(* An exception never makes a rule apply. *)
let check (r : Method.tquant_rule) (sq : sequent) : verdict =
  let name = Method.tquant_rule_name r in
  let refused msg =
    Refused (Printf.sprintf "The rule %s does not apply: %s" name msg) in
  let too_large = Printf.sprintf
    "the formulas of the obligation are too large after expanding all \
     definitions (more than %d nodes).  The rules for temporal quantifiers \
     expand every definition, also the ones that are not cited"
    Ee_translate.max_nodes in
  try
    let verdict = match request r with
      | Some rq -> kernel_rule rq sq
      | None -> Accepted (E_tquant_auxiliary.check r sq) in
    match verdict with
    | Accepted how -> Accepted (Printf.sprintf "%s: %s" name how)
    | Refused msg -> refused msg
  with
  | Ee_translate.Refuse msg | E_tquant_auxiliary.Refuse msg -> refused msg
  | Ee_translate.Too_large | E_tquant_auxiliary.Too_large -> refused too_large
  | Stack_overflow ->
      refused "a formula of the obligation is too deeply nested after \
               expanding all definitions"
  | Util.Internal_timeout ->
      refused "the check did not finish within tlapm's internal time limit; \
               the formulas of the obligation are probably too large after \
               expanding all definitions"
  | e -> refused ("internal error (" ^ Printexc.to_string e ^ ")")


let fingerprint : string pfuncs = make "Expr.Tquant.fingerprint"

let with_fingerprint r ob =
  let verdict = match check r ob.core with
    | Accepted _ -> "accepted"
    | Refused _ -> "refused" in
  assign ob fingerprint (Method.tquant_rule_name r ^ " " ^ verdict)


let dump ?(all = false) (ff : Format.formatter) (sq : sequent) : unit =
  let open Format in
  try
    let v = Ee_translate.view sq in
    let pr = Ee_print.make v in
    let verdict why f = match why pr f with
      | None -> "yes"
      | Some reason -> "NO (" ^ reason ^ ")" in
    let show_formula f =
      fprintf ff "       SI: %s@,       WF: %s@,       %s@,"
        (verdict Ee_explain.not_si f) (verdict Ee_explain.not_wf f)
        (Ee_print.term pr f) in
    let hidden = ref 0 in
    let content p (c : Ee_translate.content) =
      let say fmt = fprintf ff ("%4d %s: " ^^ fmt ^^ "@,") p (Ee_print.name pr p) in
      let visibility usable = if usable then "usable" else "hidden" in
      match c with
      | Nothing ->
          begin match v.context.(p).core with
            | Flex _ -> say "VARIABLE"
            | Fresh _ -> say "declaration"
            | _ -> ()
          end
      | Assumption {usable ; formula} ->
          say "%s ASSUMPTION" (visibility usable); show_formula formula
      | Unknown_assumption {usable ; reason} ->
          say "%s ASSUMPTION that cannot be analysed: %s"
            (visibility usable) reason
      | Proved _ -> say "proved fact@,       %s" (Ee_print.hypothesis pr p)
      | Omitted (_, Some reason) ->
          say "proved fact that cannot be used: %s@,       %s" reason
            (Ee_print.hypothesis pr p)
      | Omitted (_, None) when all ->
          say "hidden proved fact@,       %s" (Ee_print.hypothesis pr p)
      | Omitted (_, None) -> incr hidden
    in
    fprintf ff "@[<v0>";
    Array.iteri content v.contents;
    if !hidden > 0 then fprintf ff "     (and %d hidden proved facts)@," !hidden;
    fprintf ff "     GOAL@,"; show_formula v.goal;
    fprintf ff "@]@."
  with
  | Ee_translate.Refuse msg -> fprintf ff "@]@.(tquant: %s)@." msg
  | e -> fprintf ff "@]@.(tquant dump failed: %s)@." (Printexc.to_string e)
