(* Tests of the checker that Isabelle has generated.  Each obligation is written by hand
   as the translation of a tlapm obligation: all definitions expanded, de Bruijn indices.
   [accept] / [refuse]: with the certificates that `Search.find` proposes and, for a
   refusal, also with the certificates given explicitly. *)

open Ee_checker.Ee_checker
open Search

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
  accept "EEIntro, variable witness" Eeintro [fact (hh (v 1) (v 0))] (ee (hh (v 2) (v 0)));
  accept "EEIntro, Spec => H(w)" Eeintro [fact (spec (v 1) ==> hh (v 1) (v 0))]
    (spec (v 1) ==> ee (hh (v 2) (v 0)));
  accept "EEIntro, chain of implications" Eeintro
    [fact (spec (v 1) ==> const "A"); fact (const "A" ==> hh (v 1) (v 0))]
    (spec (v 1) ==> ee (hh (v 2) (v 0)));
  (* new with respect to e_tquant.ml: the witness is the state function <<y, w>> *)
  let t = tuple [v 1; v 0] in
  accept "EEIntro, tuple witness" Eeintro [fact (box_act (p t === t) t)] (ee (box_act (p (v 0) === v 0) (v 0)));
  accept "EEIntroFrom, [](x = t)" Eeintro
    [seq 1 [spec (v 2) &&& box (v 0 === tuple [v 2; v 1])] (hh (v 2) (v 0))]
    (spec (v 1) ==> ee (hh (v 2) (v 0)));
  accept "EEElim" Eeelim
    [fact (ee (hh (v 2) (v 0))); seq 1 [] (hh (v 2) (v 0) ==> box (v 2 === v 2))]
    (box (v 1 === v 1));
  accept "EEElim, in an antecedent, side hypothesis, hidden SI assumption" Eeelim
    [hidden (box (v 0 === zero)); assume (spec (v 1));
     seq 1 [spec (v 2); hh (v 2) (v 0)] (box (v 1 === zero))]
    (ee (hh (v 2) (v 0)) ==> box (v 0 === zero));
  accept "EEElim, two variables" Eeelim
    [fact (ee (ee (hh (v 1) (v 0)))); seq 2 [hh (v 1) (v 0)] (const "C")] (const "C");
  accept "EEElim, goal ~\\EE x : F" Eeelim [seq 1 [] (not_ (hh (v 2) (v 0)))] (not_ (ee (hh (v 2) (v 0))));
  accept "EEElim, WF and SF in the goal" Eeelim
    [fact (ee (hh (v 1) (v 0))); seq 1 [hh (v 1) (v 0)] (mk_WF (v 1) (p (v 1) =/= v 1) &&& mk_SF (v 1) tt)]
    (mk_WF (v 0) (p (v 0) =/= v 0) &&& mk_SF (v 0) tt);
  accept "AAIntro" Aaintro [seq 1 [spec (v 2)] (hh (v 2) (v 0) ==> const "C")]
    (spec (v 1) ==> aa (hh (v 2) (v 0) ==> const "C"));
  accept "AAElim, from Spec => \\AA" Aaelim [fact (spec (v 1) ==> aa (hh (v 2) (v 0) ==> const "C"))]
    (spec (v 1) ==> (hh (v 1) (v 0) ==> const "C"));
  accept "AAElim, tuple" Aaelim [fact (aa (box_act (p (v 0) === v 0) (v 0)))] (box_act (p t === t) t);
  accept "TRACE" Trace [] trace_formula;
  accept "INSERT" Insert [] insert_formula

(* ---- Refused: shapes of test/soundness_tests/tquant_<name>_stest.tla ----------------------- *)

(* F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x, y>> *)
let bad x y =
  (x === zero) &&& box_act (((x === zero) &&& ((p x === one) &&& (p y === y)))
                            ||| ((x === one) &&& (p x === zero))) (tuple [x; y])

let () =
  let y = v 0 in
  refuse "eeelim_action_goal" Eeelim
    [assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] (p (v 1) === v 1)] (p y === y);
  refuse "eeelim_action_assumption" Eeelim
    [assume (p y =/= y); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_hidden_action_assumption" Eeelim
    [hidden (p y =/= y); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_action_antecedent" Eeelim
    [assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] (p y =/= y ==> ff);
  refuse "eeelim_assumed_sequent" Eeelim
    [assume (ee (bad (v 0) (v 1))); assume (TParam (PTemporal, nat 0, nat 7))] ff;
  refuse "eeelim_temporal_param" Eeelim
    [assume (TParam (PTemporal, nat 0, nat 0)); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_other_body" Eeelim [seq 1 [ff] ff] (ee tt ==> ff);
  refuse "eeelim_other_conclusion" Eeelim [fact (ee tt); seq 1 [tt] (v 0 === v 0)] (v 0 === v 0);
  refuse "eeelim_lead_unavailable" Eeelim [seq ~lead:[y =/= y] 1 [v 0 === zero] ff] (ee (v 0 === zero) ==> ff);
  (* [][ []~(y' = y) ]_z: the action is a temporal formula *)
  refuse "eeelim_tsublax" Eeelim
    [assume (box_act (box (not_ (p (v 0) === v 0))) (v 1)); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;
  refuse "eeelim_boxed_action" Eeelim
    [assume (box (p y =/= y)); assume (ee (bad (v 0) (v 1))); seq 1 [bad (v 0) (v 1)] ff] ff;

  let nen a b = not_ (TEnabled (p a =/= p b)) in
  refuse "eeintro_witness_in_body" Eeintro ~certificates:[EEIntro [v 1]; EEIntro [v 0]]
    [fact (nen (v 1) (v 1))] (ee (nen (v 0) (v 2)));
  refuse "eeintro_noninjective" Eeintro ~certificates:[EEIntro [v 1; v 1]]
    [fact (nen (v 1) (v 1))] (ee (ee (nen (v 1) (v 0))));
  (* the same through WF: theorem WF_intro_unsound of Counterexamples.thy *)
  let fair x y = mk_WF x ((p x =/= x) &&& (p y === y)) &&& box_act ff x in
  refuse "WF_intro_unsound" Eeintro ~certificates:[EEIntro [v 1]]
    [fact (fair (v 1) (v 1))] (ee (fair (v 0) (v 2)));
  (* here y is under the ENABLED, but not y': the substitution is correct *)
  accept "WF, witness unprimed under ENABLED" Eeintro
    [fact (mk_WF (v 1) (p (v 1) === v 1))] (ee (mk_WF (v 0) (p (v 0) === v 2)));
  (* a state function under ENABLED *)
  refuse "ENABLED, constant witness" Eeintro ~certificates:[EEIntro [zero]]
    [fact (not_ (TEnabled (p zero === one)))] (ee (not_ (TEnabled (p (v 0) === one))));
  refuse "action witness" Eeintro ~certificates:[EEIntro [p y]] [fact (p y === zero)] (ee (v 0 === zero));
  (* A == ~ \EE q : (y' # y), an ill-formed formula *)
  let a y = not_ (ee (p y =/= y)) in
  refuse "eeintro_nonsi_body" Eeintro ~certificates:[EEIntro [v 1]]
    [assume (a (v 1)); assume (box (v 1 === zero)); fact (box (v 1 === zero) &&& a (v 1))]
    (ee (box (v 0 === zero) &&& a (v 2)));

  refuse "ill-formed goal" Eeintro ~certificates:[EEIntro [v 1]] [fact (p (v 1) === v 1)] (ee (p (v 0) === v 0));
  refuse "ill-formed fact" Eeelim [fact (ee (p (v 0) =/= v 0)); seq 1 [p (v 0) =/= v 0] (const "C")] (const "C");

  let some = [EEIntroFrom [zero]; EEIntroFrom [one]; EEIntroFrom [y]; EEIntro [zero]; EEIntro [y]] in
  refuse "eeintro_eq_self" Eeintro ~certificates:some
    [seq 1 [box (v 0 === ifte (v 0 === zero) one zero)] ff] (ee ff);
  refuse "eeintro_eq_unboxed" Eeintro ~certificates:some [seq 1 [v 0 === zero; box (v 0 === one)] ff] (ee ff);
  refuse "eeintro_eq_two_equations" Eeintro ~certificates:some
    [seq 1 [box (v 0 === zero); box (v 0 === one)] ff] (ee ff);
  refuse "eeintro_eq_side_shadow" Eeintro ~certificates:some
    [assume (box (v 0 === one)); seq 1 [box (v 0 === zero); box (v 0 === one)] ff] (ee ff);
  refuse "eeintro_implication_circular" Eeintro ~certificates:[EEIntro [y]] [fact (hh y y ==> hh y y)] (ee (hh (v 1) (v 0)));

  refuse "aaintro_hyp_mentions_var" Aaintro [seq 1 [box (v 0 === zero)] (box (v 0 === zero))] (aa (box (v 0 === zero)));
  refuse "aaintro_action_assumption" Aaintro
    [assume (p y =/= y); seq 1 [] (not_ (bad (v 0) (v 1)))] (aa (not_ (bad (v 0) (v 1))));
  let en a b = TEnabled (p a =/= p b) in
  refuse "aaelim_noninjective" Aaelim ~certificates:[AAElim [v 1; v 1]]
    [fact (aa (aa (en (v 1) (v 0))))] (en (v 1) (v 1));
  refuse "aaelim_wrong_instance" Aaelim ~certificates:[AAElim [v 0]; AAElim [v 1]]
    [fact (aa ((v 0 === zero) &&& (p (v 0) === v 0)))] ((v 0 === zero) &&& (p (v 1) === v 1));
  refuse "TRACE for another formula" Trace [] (aa (ee (ee ff)));
  refuse "INSERT without its premise" Insert []
    (match insert_formula with
     | TNot (TEE (TNot (TNot (TEE (TNot (TImp (_, f))))))) -> aa (aa f)
     | _ -> insert_formula)

let () =
  Printf.printf "%d tests, %d failures\n" !count !failures;
  exit (if !failures = 0 then 0 else 1)
