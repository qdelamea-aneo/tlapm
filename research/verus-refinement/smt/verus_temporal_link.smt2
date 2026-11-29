;; =============================================================================
;;  O4: the temporal formula of the Verus side, as translated by Verus itself,
;;      implies the common SMT semantics V.Spec used in refinement.smt2.
;;
;;  Loaded after verus_temporal_theory.smt2 (Verus' translation of module
;;  `temporal` of counter.rs, i.e. the verus-tla embedding:
;;     c_spec() == lift_state(init).and(always(lift_action(next)))
;;  over executions ex : spec_fn(nat) -> CState).
;;  Hand-written part: only the link sigma(n) = ex.nat_to_state(n).
;; =============================================================================
(declare-const ex! counter!t%tla_defs.t%Execution.)
(define-fun sigma ((n Int)) Poly
  (%%apply%%0 (counter!t%tla_defs.t%Execution./Execution/nat_to_state ex!) (I n)))

;; Verus' own encoding of   ex |= c_spec()
(define-fun VerusTemporal.c_spec_holds () Bool
  (and (has_type (Poly%counter!t%tla_defs.t%Execution. ex!)
                 (TYPE%counter!t%tla_defs.t%Execution. $ TYPE%counter!t%plain.t%CState.))
       (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%plain.t%CState.
          (Poly%counter!t%tla_defs.t%TempPred. (counter!t%temporal.c_spec.? (I 0)))
          (Poly%counter!t%tla_defs.t%Execution. ex!))))

;; Instantiation hint (semantically empty: a fresh predicate applied to a term).
;; It asks the e-matcher to unfold Verus' `always` at the skolem point n0,
;; exactly what `assert forall |i| .. by {..}` does in a Verus proof.
(declare-const n0 Int)
(declare-fun hint (Bool) Bool)
(assert (hint (counter!t%tla_defs.impl&%1.satisfied_by.? $ TYPE%counter!t%plain.t%CState.
   (Poly%counter!t%tla_defs.t%TempPred. (counter!t%tla_defs.lift_action.? $ TYPE%counter!t%plain.t%CState.
      (Poly%t%fun%2. (counter!t%temporal.c_next_pred.? (I 0)))))
   (Poly%counter!t%tla_defs.t%Execution.
      (counter!t%tla_defs.impl&%0.suffix.? $ TYPE%counter!t%plain.t%CState.
         (Poly%counter!t%tla_defs.t%Execution. ex!) (I n0))))))

(echo "O4  Spec_V : Verus(ex |= c_spec) => sigma |= V.Init /\ []V.Next     (expect unsat)")
;; negation of  c_spec_holds => V.Spec(sigma),  with the inner forall skolemized at n0
(assert VerusTemporal.c_spec_holds)
(assert (or (not (V.Init (sigma 0)))
            (and (>= n0 0) (not (V.is_state (sigma n0))))
            (and (>= n0 0) (not (V.Next (sigma n0) (sigma (+ n0 1)))))))
(check-sat)
