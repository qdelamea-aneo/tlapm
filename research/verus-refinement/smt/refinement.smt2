;; =============================================================================
;;  Refinement  Verus `counter::plain`  ==>  TLA+ `Counter`, written in SMT-LIB.
;;
;;  This file is hand-written.  It is loaded after
;;    verus_theory.smt2  (Verus' translation of counter.rs:   V.is_state, V.Init, V.Next, V.x)
;;    tla_theory.smt2    (TLAPS' translation of Counter.tla:  TLA.Init, TLA.Next, TLA.Int)
;;  and uses nothing but those two interfaces.  Each obligation is checked in
;;  its own (push)/(pop): `unsat` = the obligation is valid.
;; =============================================================================

;; -----------------------------------------------------------------------------
;; Refinement mapping  R : Verus state -> TLA+ state.
;; TLA+ has one variable x (an untyped value, sort Idv); Verus has a struct
;; with a field x : nat.  The mapping sends the Verus integer into the TLA+
;; universe through TLAPS' own integer embedding.
;; -----------------------------------------------------------------------------
(define-fun R.x ((s Poly)) Idv (TLA.Int (V.x s)))

;; [Next]_x of TLA+, i.e.  Next \/ x' = x   (built from TLAPS' Next).
(define-fun TLA.BoxNext ((x Idv) (x_p Idv)) Bool (or (TLA.Next x x_p) (= x_p x)))

;; =============================================================================
;; O1 (Init):  forall s.  V.Init(s)  ==>  TLA.Init(R(s))
;; =============================================================================
(push)
(echo "O1  Init   : V.Init(s) => TLA.Init(R(s))                         (expect unsat)")
(assert (not (forall ((s Poly))
  (=> (and (V.is_state s) (V.Init s))
      (TLA.Init (R.x s))))))
(check-sat)
(pop)

;; =============================================================================
;; O2 (Next):  forall s t.  V.Next(s,t)  ==>  [TLA.Next]_x (R(s), R(t))
;; =============================================================================
(push)
(echo "O2  Next   : V.Next(s,t) => [TLA.Next]_x(R(s),R(t))              (expect unsat)")
(assert (not (forall ((s Poly) (t Poly))
  (=> (and (V.is_state s) (V.is_state t) (V.Next s t))
      (TLA.BoxNext (R.x s) (R.x t))))))
(check-sat)
(pop)

;; =============================================================================
;; O3 (Spec):  for every behaviour sigma : Nat -> Verus state,
;;      sigma |= V.Init /\ [] V.Next      ==>     R o sigma |= Init /\ [][Next]_x
;;
;; A behaviour is an uninterpreted function sigma : Int -> Poly (indices >= 0).
;; Since sigma is a free symbol, `unsat` of the negation means "for all sigma".
;; The temporal operator is given its standard TLA semantics for this
;; fragment (Lamport, "The Temporal Logic of Actions", sec. 2-3):
;;      sigma |= P /\ [][A]_v   iff   P(sigma 0) /\ forall n >= 0. [A]_v(sigma n, sigma n+1)
;; TLAPS does not translate [] to SMT (its SMT front-end abstracts [] into an
;; opaque atom); this definition is the only semantic piece written by hand.
;; =============================================================================
(declare-fun sigma (Int) Poly)

(define-fun V.Spec () Bool
  (and (V.Init (sigma 0))
       (forall ((n Int)) (! (=> (>= n 0) (V.is_state (sigma n)))
                            :pattern ((sigma n))))
       (forall ((n Int)) (! (=> (>= n 0) (V.Next (sigma n) (sigma (+ n 1))))
                            :pattern ((sigma n) (sigma (+ n 1)))))))

(define-fun TLA.Spec_of_R_sigma () Bool
  (and (TLA.Init (R.x (sigma 0)))
       (forall ((n Int)) (=> (>= n 0)
                             (TLA.BoxNext (R.x (sigma n)) (R.x (sigma (+ n 1))))))))

;; O3a: directly from the Verus and TLAPS definitions.
(push)
(echo "O3a Spec   : sigma |= V.Spec => R(sigma) |= TLA.Spec  (direct)    (expect unsat)")
(assert (not (=> V.Spec TLA.Spec_of_R_sigma)))
(check-sat)
(pop)

;; O3b: the classical refinement rule, in SMT: Spec follows from O1 and O2
;; alone (taken as lemmas), without unfolding V.Init / V.Next / TLA.Init /
;; TLA.Next.  The definitions are hidden behind fresh uninterpreted symbols.
(push)
(echo "O3b Spec   : O1 /\ O2 => (V.Spec => R(sigma) |= TLA.Spec)  (modular) (expect unsat)")
(declare-fun vI (Poly) Bool)
(declare-fun vN (Poly Poly) Bool)
(declare-fun tI (Idv) Bool)
(declare-fun tN (Idv Idv) Bool)
(declare-fun r (Poly) Idv)
(declare-fun st (Poly) Bool)
(assert (forall ((s Poly)) (! (=> (and (st s) (vI s)) (tI (r s))) :pattern ((vI s)))))
(assert (forall ((s Poly) (t Poly)) (! (=> (and (st s) (st t) (vN s t)) (or (tN (r s) (r t)) (= (r t) (r s))))
                                       :pattern ((vN s t)))))
(assert (not (=>
  (and (vI (sigma 0))
       (forall ((n Int)) (! (=> (>= n 0) (st (sigma n))) :pattern ((sigma n))))
       (forall ((n Int)) (! (=> (>= n 0) (vN (sigma n) (sigma (+ n 1)))) :pattern ((sigma n) (sigma (+ n 1))))))
  (and (tI (r (sigma 0)))
       (forall ((n Int)) (=> (>= n 0) (or (tN (r (sigma n)) (r (sigma (+ n 1))))
                                          (= (r (sigma (+ n 1))) (r (sigma n))))))))))
(check-sat)
(pop)

;; =============================================================================
;; Converse direction (not required for refinement; gives confidence that the
;; two machines are the same up to R).
;; =============================================================================
(push)
(echo "C1  Init<= : TLA.Init(R(s)) => V.Init(s)                         (expect unsat)")
(assert (not (forall ((s Poly))
  (=> (and (V.is_state s) (TLA.Init (R.x s))) (V.Init s)))))
(check-sat)
(pop)

(push)
(echo "C2  Next<= : [TLA.Next]_x(R(s),R(t)) => V.Next(s,t)              (expect unsat)")
(assert (not (forall ((s Poly) (t Poly))
  (=> (and (V.is_state s) (V.is_state t) (TLA.BoxNext (R.x s) (R.x t))) (V.Next s t)))))
(check-sat)
(pop)

;; Sanity: the combined theory is not contradictory (a satisfiable query must
;; not come out unsat). Expect `sat` or `unknown`, never `unsat`.
(push)
(echo "S   Sanity : V.Init(s) /\ TLA.Init(R(s)) satisfiable                 (expect not unsat)")
(declare-const s0 Poly)
(assert (V.is_state s0))
(assert (V.Init s0))
(assert (TLA.Init (R.x s0)))
(check-sat)
(pop)
