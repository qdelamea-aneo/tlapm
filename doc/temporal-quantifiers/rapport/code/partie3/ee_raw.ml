(* Instrument of the report, not part of tlapm: prints the obligation and the
   certificate exactly as they are given to Ee_checker.check. *)
open Ee_checker.Ee_checker
let rec int = function Zero_nat -> 0 | Suc n -> 1 + int n
let sym = function
  | Num s -> Printf.sprintf "(Num %S)" s | Plus -> "Plus" | Minus -> "Minus"
  | Nats -> "Nats" | In -> "In" | SetMinus -> "SetMinus" | Enum -> "Enum"
  | Tuple -> "Tuple" | Apply -> "Apply" | If -> "If"
  | Name s -> Printf.sprintf "(Name %S)" s
let level = function PState -> "PState" | PAction -> "PAction" | PTemporal -> "PTemporal"
let rec tm ff t =
  let open Format in
  let node name l = fprintf ff "@[<hv 2>(%s" name; List.iter (fun x -> fprintf ff "@ %a" tm x) l; fprintf ff ")@]" in
  match t with
  | TVar n -> fprintf ff "(TVar %d)" (int n)
  | TRigid n -> fprintf ff "(TRigid %d)" (int n)
  | TParam (l, k, p) -> fprintf ff "(TParam %s %d %d)" (level l) (int k) (int p)
  | TBool b -> fprintf ff "(TBool %b)" b
  | TOp (s, []) -> fprintf ff "(TOp %s [])" (sym s)
  | TOp (s, es) -> fprintf ff "@[<hv 2>(TOp %s@ %a)@]" (sym s) list es
  | TBind (s, n, ds, b) -> fprintf ff "@[<hv 2>(TBind %s %d@ %a@ %a)@]" (sym s) (int n) list ds tm b
  | TEq (a, b) -> node "TEq" [a; b] | TNot a -> node "TNot" [a]
  | TAnd (a, b) -> node "TAnd" [a; b] | TOr (a, b) -> node "TOr" [a; b]
  | TImp (a, b) -> node "TImp" [a; b] | TPrime a -> node "TPrime" [a]
  | TEnabled a -> node "TEnabled" [a] | TSquare (a, b) -> node "TSquare" [a; b]
  | TBox a -> node "TBox" [a] | TEE a -> node "TEE" [a]
and list ff es =
  Format.fprintf ff "@[<hv 1>[%a]@]"
    (Format.pp_print_list ~pp_sep:(fun ff () -> Format.fprintf ff ",@ ") tm) es
let hyp ff = function
  | Assumed (u, f) -> Format.fprintf ff "@[<hv 2>Assumed %b@ %a@]" u tm f
  | Derived (ps, k, hs, c) ->
      Format.fprintf ff "@[<hv 2>Derived %a %d %a@ %a@]" list ps (int k) list hs tm c
let rule ff = function
  | EEIntro es -> Format.fprintf ff "@[<hv 2>EEIntro@ %a@]" list es
  | EEIntroFrom es -> Format.fprintf ff "@[<hv 2>EEIntroFrom@ %a@]" list es
  | EEElim -> Format.fprintf ff "EEElim" | AAIntro -> Format.fprintf ff "AAIntro"
  | AAElim es -> Format.fprintf ff "@[<hv 2>AAElim@ %a@]" list es
  | TraceAxiom -> Format.fprintf ff "TraceAxiom" | InsertAxiom -> Format.fprintf ff "InsertAxiom"
let show (Obligation (hs, g)) r =
  let ff = Format.err_formatter in
  Format.pp_set_margin ff 100;
  Format.fprintf ff "@[<v>=== OBLIGATION@,";
  List.iteri (fun i h -> Format.fprintf ff "%2d  %a@," i hyp h) hs;
  Format.fprintf ff "GOAL@,    %a@,CERTIFICATE@,    " tm g;
  (match r with None -> Format.fprintf ff "none" | Some r -> rule ff r);
  (match r, g with
   | Some (EEIntro es), _ ->
     (match ee_instance es g with
      | Some f ->
        let av = available hs [] in
        Format.fprintf ff "@,INSTANCE, conjunct by conjunct";
        List.iter (fun c -> Format.fprintf ff "@,  %b  %a" (among c av) tm c) (conjuncts f)
      | None -> Format.fprintf ff "@,no instance")
   | _ -> ());
  Format.fprintf ff "@,=== END@]@."
