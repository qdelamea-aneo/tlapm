;; Proof obligation:
;;	ASSUME NEW CONSTANT CONSTANT_VInit_(_),
;;	       NEW CONSTANT CONSTANT_VNext_(_, _),
;;	       NEW CONSTANT CONSTANT_VX_(_),
;;	       NEW VARIABLE VARIABLE_s_
;;	PROVE  CONSTANT_VNext_(VARIABLE_s_, ?VARIABLE_s_#prime)
;;	       => CONSTANT_VX_(?VARIABLE_s_#prime) = CONSTANT_VX_(VARIABLE_s_) + 1
;;	          \/ CONSTANT_VX_(?VARIABLE_s_#prime) = CONSTANT_VX_(VARIABLE_s_)
;; TLA+ Proof Manager development
;; Proof obligation #3
;; Generated from file "./CounterRefinement.tla", line 32, characters 3-4

(set-logic UFNIA)

;; Sorts

(declare-sort Idv 0)

;; Hypotheses

(declare-fun smt__TLA____Cast__Int (Int) Idv)

(declare-fun smt__TLA____IntPlus (Idv Idv) Idv)

(declare-fun smt__TLA____IntSet () Idv)

(declare-fun smt__TLA____Mem (Idv Idv) Bool)

(declare-fun smt__TLA____Proj__Int (Idv) Int)

(declare-fun smt__TLA____SetExtTrigger (Idv Idv) Bool)

(declare-fun smt__TLA____Tt__Idv () Idv)

;; Axiom: SetExt
(assert
  (!
    (forall ((smt__x Idv) (smt__y Idv))
      (!
        (=>
          (forall ((smt__z Idv))
            (= (smt__TLA____Mem smt__z smt__x)
              (smt__TLA____Mem smt__z smt__y))) (= smt__x smt__y))
        :pattern ((smt__TLA____SetExtTrigger smt__x smt__y))))
    :named |SetExt|))

;; Axiom: CastInjAlt Int
(assert
  (!
    (forall ((smt__x Int))
      (! (= smt__x (smt__TLA____Proj__Int (smt__TLA____Cast__Int smt__x)))
        :pattern ((smt__TLA____Cast__Int smt__x)))) :named |CastInjAlt Int|))

;; Axiom: TypeGuardIntro Int
(assert
  (!
    (forall ((smt__z Int))
      (! (smt__TLA____Mem (smt__TLA____Cast__Int smt__z) smt__TLA____IntSet)
        :pattern ((smt__TLA____Cast__Int smt__z))))
    :named |TypeGuardIntro Int|))

;; Axiom: TypeGuardElim Int
(assert
  (!
    (forall ((smt__x Idv))
      (!
        (=> (smt__TLA____Mem smt__x smt__TLA____IntSet)
          (= smt__x (smt__TLA____Cast__Int (smt__TLA____Proj__Int smt__x))))
        :pattern ((smt__TLA____Mem smt__x smt__TLA____IntSet))))
    :named |TypeGuardElim Int|))

;; Axiom: Typing TIntPlus
(assert
  (!
    (forall ((smt__x1 Int) (smt__x2 Int))
      (!
        (=
          (smt__TLA____IntPlus (smt__TLA____Cast__Int smt__x1)
            (smt__TLA____Cast__Int smt__x2))
          (smt__TLA____Cast__Int (+ smt__x1 smt__x2)))
        :pattern ((smt__TLA____IntPlus (smt__TLA____Cast__Int smt__x1)
                    (smt__TLA____Cast__Int smt__x2)))))
    :named |Typing TIntPlus|))

; hidden fact

; hidden fact

; omitted declaration of 'CONSTANT_EnabledWrapper_' (second-order)

; omitted declaration of 'CONSTANT_CdotWrapper_' (second-order)

(declare-fun smt__CONSTANT__VInit__ (Idv) Idv)

(declare-fun smt__CONSTANT__VNext__ (Idv Idv) Idv)

(declare-fun smt__CONSTANT__VX__ (Idv) Idv)

(declare-fun smt__VARIABLE__s__ () Idv)

(declare-fun smt__VARIABLE__s____prime () Idv)

; hidden fact

; hidden fact

; omitted declaration of 'CONSTANT_A!EnabledWrapper_' (second-order)

; omitted declaration of 'CONSTANT_A!CdotWrapper_' (second-order)

(declare-fun smt__STATE__Aexclamationmark__Init__ () Idv)

(declare-fun smt__TEMPORAL__Aexclamationmark__Spec__ () Idv)

(declare-fun smt__STATE__Aexclamationmark__TypeOK__ () Idv)

; hidden fact

(declare-fun smt__TEMPORAL__VSpec__ () Idv)

; hidden fact

;; Goal
(assert
  (!
    (not
      (=>
        (=
          (smt__CONSTANT__VNext__ smt__VARIABLE__s__
            smt__VARIABLE__s____prime) smt__TLA____Tt__Idv)
        (or
          (= (smt__CONSTANT__VX__ smt__VARIABLE__s____prime)
            (smt__TLA____IntPlus (smt__CONSTANT__VX__ smt__VARIABLE__s__)
              (smt__TLA____Cast__Int 1)))
          (= (smt__CONSTANT__VX__ smt__VARIABLE__s____prime)
            (smt__CONSTANT__VX__ smt__VARIABLE__s__))))) :named |Goal|))

(check-sat)
(exit)
