(* Tests of the checker that Isabelle has generated.  Each obligation is written by hand
   as the translation of a tlapm obligation: all definitions expanded, de Bruijn indices.
   [accept] / [refuse]: with the certificates that `Ee_search.find` proposes and, for a
   refusal, also with the certificates given explicitly. *)

open Tlapm_lib.Expr
open Ee_checker.Ee_checker
let nat = Ee_translate.nat
let find = Ee_search.find

(* notation *)
let v i = TVar (nat i)
let num s = TOp (Num s, [])
let zero = num "0" and one = num "1"
let tuple es = TOp (Tuple, es)
let ( === ) a b = TEq (a, b)
let ( =/= ) a b = mk_neq a b
let ( &&& ) a b = TAnd (a, b)
let ( ||| ) a b = TOr (a, b)
let ( ==> ) a b = TImp (a, b)
let not_ a = TNot a
let p e = TPrime e
let box e = TBox e
let box_act a s = TBox (TSquare (a, s))
let ff = TBool false and tt = TBool true
let ee f = TEE f and aa f = mk_AA f
let ifte a b c = TOp (If, [a; b; c])
let const c = TOp (Name c, [])

let fact c = Derived ([], Zero_nat, [], c)
let seq ?(lead = []) k hs c = Derived (lead, nat k, hs, c)
let assume f = Assumed (true, f)
let hidden f = Assumed (false, f)

let failures = ref 0 and count = ref 0
let report name ok = incr count; if not ok then (incr failures; Printf.printf "FAILED  %s\n" name)

let accept name rq hyps goal =
  report name (find rq (Obligation (hyps, goal)) <> None)

let refuse ?(certificates = []) name rq hyps goal =
  let ob = Obligation (hyps, goal) in
  report name (find rq ob = None && not (List.exists (fun r -> check r ob) certificates))

(* ---- Accepted ------------------------------------------------------------------------ *)

(* H(y, h) == h = 0 /\ [][h' = h + 1]_<<h, y>> *)
let hh y h = (h === zero) &&& box_act (p h === TOp (Plus, [h; one])) (tuple [h; y])
let spec y = (y === zero) &&& box_act (p y === TOp (Plus, [y; one])) y

let () =
  (* context: y = 1, w = 0 *)
  accept "EEIntro, variable witness" Ee_search.EEIntro [fact (hh (v 1) (v 0))] (ee (hh (v 2) (v 0)));
  accept "EEIntro, Spec => H(w)" Ee_search.EEIntro [fact (spec (v 1) ==> hh (v 1) (v 0))]
    (spec (v 1) ==> ee (hh (v 2) (v 0)));
  accept "EEIntro, chain of implications" Ee_search.EEIntro
    [fact (spec (v 1) ==> const "A"); fact (const "A" ==> hh (v 1) (v 0))]
    (spec (v 1) ==> ee (hh (v 2) (v 0)));
  (* the witness is the state function <<y, w>> *)
  let t = tuple [v 1; v 0] in
  accept "EEIntro, tuple witness" Ee_search.EEIntro [fact (box_act (p t === t) t)] (ee (box_act (p (v 0) === v 0) (v 0)));
  accept "EEIntroFrom, [](x = t)" Ee_search.EEIntro
    [seq 1 [spec (v 2) &&& box (v 0 === tuple [v 2; v 1])] (hh (v 2) (v 0))]
    (spec (v 1) ==> ee (hh (v 2) (v 0)));
  accept "EEElim" Ee_search.EEElim
    [fact (ee (hh (v 2) (v 0))); seq 1 [] (hh (v 2) (v 0) ==> box (v 2 === v 2))]
    (box (v 1 === v 1));
  accept "EEElim, in an antecedent, side hypothesis, hidden SI assumption" Ee_search.EEElim
    [hidden (box (v 0 === zero)); assume (spec (v 1));
     seq 1 [spec (v 2); hh (v 2) (v 0)] (box (v 1 === zero))]
    (ee (hh (v 2) (v 0)) ==> box (v 0 === zero));
  accept "EEElim, two variables" Ee_search.EEElim
    [fact (ee (ee (hh (v 1) (v 0)))); seq 2 [hh (v 1) (v 0)] (const "C")] (const "C");
  accept "EEElim, goal ~\\EE x : F" Ee_search.EEElim [seq 1 [] (not_ (hh (v 2) (v 0)))] (not_ (ee (hh (v 2) (v 0))));
  accept "EEElim, WF and SF in the goal" Ee_search.EEElim
    [fact (ee (hh (v 1) (v 0))); seq 1 [hh (v 1) (v 0)] (mk_WF (v 1) (p (v 1) =/= v 1) &&& mk_SF (v 1) tt)]
    (mk_WF (v 0) (p (v 0) =/= v 0) &&& mk_SF (v 0) tt);
  accept "AAIntro" Ee_search.AAIntro [seq 1 [spec (v 2)] (hh (v 2) (v 0) ==> const "C")]
    (spec (v 1) ==> aa (hh (v 2) (v 0) ==> const "C"));
  accept "AAElim, from Spec => \\AA" Ee_search.AAElim [fact (spec (v 1) ==> aa (hh (v 2) (v 0) ==> const "C"))]
    (spec (v 1) ==> (hh (v 1) (v 0) ==> const "C"));
  accept "AAElim, tuple" Ee_search.AAElim [fact (aa (box_act (p (v 0) === v 0) (v 0)))] (box_act (p t === t) t);
  accept "TRACE" Ee_search.Trace [] trace_formula;
  accept "INSERT" Ee_search.Insert [] insert_formula

(* ---- Refused: shapes of test/soundness_tests/tquant_<name>_stest.tla ----------------------- *)

(* F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x, y>> *)
let bad x y =
  (x === zero) &&& box_act (((x === zero) &&& ((p x === one) &&& (p y === y)))
                            ||| ((x === one) &&& (p x === zero))) (tuple [x; y])

let () =
  let y = v 0 in
  refuse "eeelim_action_goal" Ee_search.EEElim
    [assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] (p (v 1) === v 1)] (p y === y);
  refuse "eeelim_action_assumption" Ee_search.EEElim
    [assume (p y =/= y); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_hidden_action_assumption" Ee_search.EEElim
    [hidden (p y =/= y); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_action_antecedent" Ee_search.EEElim
    [assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] (p y =/= y ==> ff);
  refuse "eeelim_assumed_sequent" Ee_search.EEElim
    [assume (ee (bad (v 0) (v 1))); assume (TParam (PTemporal, nat 0, nat 7))] ff;
  refuse "eeelim_temporal_param" Ee_search.EEElim
    [assume (TParam (PTemporal, nat 0, nat 0)); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_other_body" Ee_search.EEElim [seq 1 [ff] ff] (ee tt ==> ff);
  refuse "eeelim_other_conclusion" Ee_search.EEElim [fact (ee tt); seq 1 [tt] (v 0 === v 0)] (v 0 === v 0);
  refuse "eeelim_lead_unavailable" Ee_search.EEElim [seq ~lead:[y =/= y] 1 [v 0 === zero] ff] (ee (v 0 === zero) ==> ff);
  (* [][ []~(y' = y) ]_z: the action is a temporal formula *)
  refuse "eeelim_tsublax" Ee_search.EEElim
    [assume (box_act (box (not_ (p (v 0) === v 0))) (v 1)); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_boxed_action" Ee_search.EEElim
    [assume (box (p y =/= y)); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;

  let nen a b = not_ (TEnabled (p a =/= p b)) in
  refuse "eeintro_witness_in_body" Ee_search.EEIntro ~certificates:[EEIntro [v 1]; EEIntro [v 0]]
    [fact (nen (v 1) (v 1))] (ee (nen (v 0) (v 2)));
  refuse "eeintro_noninjective" Ee_search.EEIntro ~certificates:[EEIntro [v 1; v 1]]
    [fact (nen (v 1) (v 1))] (ee (ee (nen (v 1) (v 0))));
  (* the same through WF: theorem WF_intro_unsound of Counterexamples.thy *)
  let fair x y = mk_WF x ((p x =/= x) &&& (p y === y)) &&& box_act ff x in
  refuse "WF_intro_unsound" Ee_search.EEIntro ~certificates:[EEIntro [v 1]]
    [fact (fair (v 1) (v 1))] (ee (fair (v 0) (v 2)));
  (* here y is under the ENABLED, but not y': the substitution is correct *)
  accept "WF, witness unprimed under ENABLED" Ee_search.EEIntro
    [fact (mk_WF (v 1) (p (v 1) === v 1))] (ee (mk_WF (v 0) (p (v 0) === v 2)));
  (* a state function under ENABLED *)
  refuse "ENABLED, constant witness" Ee_search.EEIntro ~certificates:[EEIntro [zero]]
    [fact (not_ (TEnabled (p zero === one)))] (ee (not_ (TEnabled (p (v 0) === one))));
  refuse "action witness" Ee_search.EEIntro ~certificates:[EEIntro [p y]] [fact (p y === zero)] (ee (v 0 === zero));
  (* A == ~ \EE q : (y' # y), an ill-formed formula *)
  let a y = not_ (ee (p y =/= y)) in
  refuse "eeintro_nonsi_body" Ee_search.EEIntro ~certificates:[EEIntro [v 1]]
    [assume (a (v 1)); assume (box (v 1 === zero)); fact (box (v 1 === zero) &&& a (v 1))]
    (ee (box (v 0 === zero) &&& a (v 2)));

  refuse "ill-formed goal" Ee_search.EEIntro ~certificates:[EEIntro [v 1]] [fact (p (v 1) === v 1)] (ee (p (v 0) === v 0));
  refuse "ill-formed fact" Ee_search.EEElim [fact (ee (p (v 0) =/= v 0)); seq 1 [p (v 0) =/= v 0] (const "C")] (const "C");

  let some = [EEIntroFrom [zero]; EEIntroFrom [one]; EEIntroFrom [y]; EEIntro [zero]; EEIntro [y]] in
  refuse "eeintro_eq_self" Ee_search.EEIntro ~certificates:some
    [seq 1 [box (v 0 === ifte (v 0 === zero) one zero)] ff] (ee ff);
  refuse "eeintro_eq_unboxed" Ee_search.EEIntro ~certificates:some [seq 1 [v 0 === zero; box (v 0 === one)] ff] (ee ff);
  refuse "eeintro_eq_two_equations" Ee_search.EEIntro ~certificates:some
    [seq 1 [box (v 0 === zero); box (v 0 === one)] ff] (ee ff);
  refuse "eeintro_eq_side_shadow" Ee_search.EEIntro ~certificates:some
    [assume (box (v 0 === one)); seq 1 [box (v 0 === zero); box (v 0 === one)] ff] (ee ff);
  refuse "eeintro_implication_circular" Ee_search.EEIntro ~certificates:[EEIntro [y]] [fact (hh y y ==> hh y y)] (ee (hh (v 1) (v 0)));

  (* a witness that is a conjunction or a disjunction: `regroup` *)
  let a = v 0 === zero and b = v 0 === one and c = v 0 === num "2" and d = v 0 === num "3" in
  let up = function TEq (TVar _, e) -> v 1 === e | _ -> assert false in
  accept "eeintro_conjunction_in_conjunction" Ee_search.EEIntro
    [fact (box (a &&& (b &&& (c &&& d))))] (ee (box (up a &&& (v 0 &&& up d))));
  accept "eeintro_disjunction_in_disjunction" Ee_search.EEIntro
    [fact (box (a ||| (b ||| (c ||| d))))] (ee (box (up a ||| (v 0 ||| up d))));
  let some = [EEIntro [a]; EEIntro [b &&& c]; EEIntro [b ||| c]; EEIntro [b]; EEIntro [c]] in
  refuse "eeintro_disjunction_in_conjunction" Ee_search.EEIntro ~certificates:some
    [fact (box (a &&& (b ||| (c &&& d))))] (ee (box (up a &&& (v 0 &&& up d))));
  refuse "eeintro_conjunction_in_disjunction" Ee_search.EEIntro ~certificates:some
    [fact (box (a ||| (b &&& (c ||| d))))] (ee (box (up a ||| (v 0 ||| up d))));
  refuse "eeintro_conjuncts_in_another_order" Ee_search.EEIntro ~certificates:[EEIntro [c &&& b]]
    [fact (box (a &&& (b &&& (c &&& d))))] (ee (box (up d &&& (v 0 &&& up a))));

  refuse "aaintro_hyp_mentions_var" Ee_search.AAIntro [seq 1 [box (v 0 === zero)] (box (v 0 === zero))] (aa (box (v 0 === zero)));
  refuse "aaintro_action_assumption" Ee_search.AAIntro
    [assume (p y =/= y); seq 1 [] (not_ (bad (v 0) (v 1)))] (aa (not_ (bad (v 0) (v 1))));
  let en a b = TEnabled (p a =/= p b) in
  refuse "aaelim_noninjective" Ee_search.AAElim ~certificates:[AAElim [v 1; v 1]]
    [fact (aa (aa (en (v 1) (v 0))))] (en (v 1) (v 1));
  refuse "aaelim_wrong_instance" Ee_search.AAElim ~certificates:[AAElim [v 0]; AAElim [v 1]]
    [fact (aa ((v 0 === zero) &&& (p (v 0) === v 0)))] ((v 0 === zero) &&& (p (v 1) === v 1));
  refuse "TRACE for another formula" Ee_search.Trace [] (aa (ee (ee ff)));
  refuse "INSERT without its premise" Ee_search.Insert []
    (match insert_formula with
     | TNot (TEE (TNot (TNot (TEE (TNot (TImp (_, f))))))) -> aa (aa f)
     | _ -> insert_formula)

let () =
  if !failures > 0 then begin
    Printf.printf "%d tests, %d failures\n" !count !failures;
    exit 1
  end
