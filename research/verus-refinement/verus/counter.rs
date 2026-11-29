// Incremental counter in Verus, three flavours:
//   (A) plain spec functions                    -> module `plain`
//   (B) a VerusSync `state_machine!`            -> module `sm`
//   (C) the TLA formula Init /\ [][Next]_x, via the verus-tla embedding
//       (anvil-verifier/verus-tla, file tla_defs.rs)  -> module `temporal`
//
// Verify with:  verus counter.rs --crate-type=lib
#![allow(unused_imports)]
use vstd::prelude::*;
use verus_state_machines_macros::state_machine;

#[path = "tla_defs.rs"]
pub mod tla_defs;

verus! {

// ---------------------------------------------------------------------------
// (A) Plain spec functions. These are the symbols we link at the SMT level.
// ---------------------------------------------------------------------------
pub mod plain {
    use vstd::prelude::*;

    pub struct CState {
        pub x: nat,
    }

    pub open spec fn init(s: CState) -> bool {
        s.x == 0
    }

    pub open spec fn incr(s: CState, t: CState) -> bool {
        t.x == s.x + 1
    }

    pub open spec fn stutter(s: CState, t: CState) -> bool {
        t == s
    }

    pub open spec fn next(s: CState, t: CState) -> bool {
        incr(s, t) || stutter(s, t)
    }

    // Anchor lemma: forces Verus to emit the SMT axioms of init/next
    // into the query context of this function (Verus prunes unused defs).
    pub proof fn anchor(s: CState, t: CState)
        ensures
            init(s) ==> s.x == 0,
            next(s, t) ==> t.x >= s.x,
    {
    }
}

// ---------------------------------------------------------------------------
// (B) VerusSync state machine. `next` is opaque and existentially quantified
//     over a generated `Step` enum, so stuttering must be an explicit step.
// ---------------------------------------------------------------------------
pub mod sm {
    use vstd::prelude::*;
    use verus_state_machines_macros::state_machine;

    state_machine!{ CounterSM {
        fields {
            pub x: nat,
        }

        init!{
            initialize() {
                init x = 0;
            }
        }

        transition!{
            increment() {
                update x = pre.x + 1;
            }
        }

        transition!{
            stutter() {
            }
        }
    }}

    // Verus-internal sanity check: the VerusSync machine and the plain
    // machine of (A) have the same init and next relations.
    pub proof fn sm_matches_plain(s: CounterSM::State, t: CounterSM::State)
        ensures
            CounterSM::State::init(s) <==> super::plain::init(super::plain::CState { x: s.x }),
            CounterSM::State::next(s, t) <==> super::plain::next(
                super::plain::CState { x: s.x },
                super::plain::CState { x: t.x },
            ),
    {
        reveal(CounterSM::State::init);
        reveal(CounterSM::State::init_by);
        reveal(CounterSM::State::next);
        reveal(CounterSM::State::next_by);
        if CounterSM::State::init(s) {
            let step = choose|step: CounterSM::Config| CounterSM::State::init_by(s, step);
            match step {
                CounterSM::Config::initialize() => {},
                _ => {},
            }
        }
        if super::plain::init(super::plain::CState { x: s.x }) {
            assert(CounterSM::State::init_by(s, CounterSM::Config::initialize()));
        }
        if CounterSM::State::next(s, t) {
            let step = choose|step: CounterSM::Step| CounterSM::State::next_by(s, t, step);
            match step {
                CounterSM::Step::increment() => {},
                CounterSM::Step::stutter() => {},
                _ => {},
            }
        }
        if super::plain::next(super::plain::CState { x: s.x }, super::plain::CState { x: t.x }) {
            if t.x == s.x + 1 {
                assert(CounterSM::State::next_by(s, t, CounterSM::Step::increment()));
            } else {
                assert(t.x == s.x);
                assert(s == t);
                assert(CounterSM::State::next_by(s, t, CounterSM::Step::stutter()));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// (C) Temporal level, inside Verus, with the verus-tla embedding.
//     Behaviours are `spec_fn(nat) -> T` (Execution<T>).
//     The abstract TLA+ spec is *transcribed* here over a TLA-side state
//     whose single variable x is an `int` (TLA+ values are untyped; `int`
//     is the most permissive Verus type that contains the reachable values).
// ---------------------------------------------------------------------------
pub mod temporal {
    use vstd::prelude::*;
    use crate::tla_defs::*;
    use crate::plain::*;

    pub struct AState {
        pub x: int,
    }

    // Counter.tla, transcribed.
    pub open spec fn a_init(a: AState) -> bool { a.x == 0 }
    pub open spec fn a_next(a: AState, b: AState) -> bool { b.x == a.x + 1 }
    // [A]_x  ==  A \/ x' = x
    pub open spec fn a_box_next(a: AState, b: AState) -> bool { a_next(a, b) || b.x == a.x }

    pub open spec fn a_init_pred() -> StatePred<AState> { |a: AState| a_init(a) }
    pub open spec fn a_next_pred() -> ActionPred<AState> { |a: AState, b: AState| a_box_next(a, b) }
    pub open spec fn c_init_pred() -> StatePred<CState> { |s: CState| init(s) }
    pub open spec fn c_next_pred() -> ActionPred<CState> { |s: CState, t: CState| next(s, t) }

    // Spec_TLA == Init /\ [][Next]_x
    pub open spec fn a_spec() -> TempPred<AState> {
        lift_state(a_init_pred()).and(always(lift_action(a_next_pred())))
    }

    // Spec_Verus == init /\ []next   (next already contains stuttering)
    pub open spec fn c_spec() -> TempPred<CState> {
        lift_state(c_init_pred()).and(always(lift_action(c_next_pred())))
    }

    // Refinement mapping  x_TLA = x_Verus  (nat -> int), lifted to behaviours.
    pub open spec fn rmap(s: CState) -> AState { AState { x: s.x as int } }

    pub open spec fn map_exec(ex: Execution<CState>) -> Execution<AState> {
        Execution { nat_to_state: |i: nat| rmap((ex.nat_to_state)(i)) }
    }

    // Spec_Verus  =>  Spec_TLA[x <- rmap]  for every behaviour.
    pub proof fn refinement(ex: Execution<CState>)
        requires c_spec().satisfied_by(ex),
        ensures a_spec().satisfied_by(map_exec(ex)),
    {
        let aex = map_exec(ex);
        assert(lift_state(a_init_pred()).satisfied_by(aex));
        assert forall |i: nat| #[trigger] lift_action(a_next_pred()).satisfied_by(aex.suffix(i)) by {
            assert(lift_action(c_next_pred()).satisfied_by(ex.suffix(i)));
            assert(aex.suffix(i).head() == rmap(ex.suffix(i).head()));
            assert(aex.suffix(i).head_next() == rmap(ex.suffix(i).head_next()));
        }
    }
}

} // verus!
