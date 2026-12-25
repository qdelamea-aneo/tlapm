# Experiment 3: prophecy variables and stuttering variables

Directory: `/home/user/ee-work/experiments/prophecy-stuttering/`. Runner: `./run.sh [-s] File.tla` (`-s` = SANY parser); raw logs in `out/`.
Binary: `run-exp/tlapm`, options `--cleanfp --toolbox 0 0`, 4 threads.

## Verdict

- **Prophecy works.** The SendInt example is proved with hiding, in both directions, with the paper's own `SpecP`. The paper's "undo" example, which needs one prediction per element, is proved for every *finite* `Data`, by induction with one use of EEProphecy per element. For an arbitrary `Data` I found no derivation; a rule for arrays is proposed.
- **Stuttering does not work with the present rules, and cannot.** All present rules are also sound for a weaker reading of `\EE` that never inserts steps, and the paper's Hour/HourMin theorem is false under that reading. One small rule is missing (EEPace, a strengthening of EEClock). With that single step OMITTED, everything else is checked, including the 59 stuttering steps per hour and fairness.
- **No soundness problem found.**

## Results

Every module gives the same last line with both parsers. "Rule steps" counts the EE pragmas in the module.

| Module | Last line (default and `--parser sany`) | Time default / sany | Rule steps | File lines | OMITTED |
|---|---|---|---|---|---|
| SendIntP | `[INFO]: All 82 obligations proved.` | 6.0 / 7.2 s | 7 | 95 | 0 |
| LossyBatch | `[INFO]: All 44 obligations proved.` | 0.5 / 2.0 s | 4 | 73 | 0 |
| SendSetUndoEE | `[INFO]: All 211 obligations proved.` | 10.7 / 13.2 s | 10 | 211 | 0 |
| ClockCountdown | `[INFO]: All 87 obligations proved.` | 1.9 / 3.4 s | 10 | 116 | 0 |
| StutterPace | `[INFO]: All 69 obligations proved.` | 1.4 / 3.3 s | 6 | 102 | **1** (EEPace) |
| HourEE | `[INFO]: All 47 obligations proved.` | 1.0 / 2.8 s | 3 | 69 | 0 here, but uses StutterPace |
| SendSetUndoGeneral | `[INFO]: All 17 obligations proved.` | 0.6 / 2.7 s | 1 | 28 | **1** (EEProphecyArray) |

Backends: the rule checker, SMT and LS4 (PTL) everywhere; Isabelle for the inductions and one step of SendIntP; Zenon for 4 obligations of SendSetUndoEE. No AXIOM or module-level ASSUME anywhere.

| Theorem | Status | Lines / rule steps |
|---|---|---|
| SendIntP!AddProphecy: `Spec => \EE p : SpecP(p)` | PROVED | 21 / 3 |
| SendIntP!RemoveProphecy: `(\EE p : SpecP(p)) => Spec` | PROVED | 6 / 1 |
| SendIntP!Refinement: `SpecP(q) /\ [](w = zbar(q)) => I2(w)!Spec` | PROVED | 14 / 0 |
| SendIntP!Equivalence: `Spec <=> \EE z : I2(z)!Spec` | PROVED | 19 / 3 with its two lemmas |
| LossyBatch!Implements, Converse: `Spec => \EE fate : HSpec(fate)` and back | PROVED | 40 / 4 |
| SendSetUndoEE!FinitePredictions: array of predictions over `{enum[i] : i \in 1..N}` | PROVED | 82 / 5 |
| SendSetUndoEE!UndoImplements: `(\EE y : SU(y)!SpecU) => \EE y : SS(y)!Spec`, `Data` finite | PROVED | 73 / 3 with refinement |
| SendSetUndoEE!Converse, any `Data` | PROVED | 12 / 2 |
| SendSetUndoGeneral!UndoEquivalence, any `Data` | PROVED WITH PROPOSED RULE OMITTED | 13 / 1 |
| ClockCountdown!HaltForever (infinite stuttering for a specification that halts) | PROVED | 34 / 5 |
| ClockCountdown!Countdown (counter that a change of `x` resets) | PROVED | 45 / 5 |
| StutterPace!Stutter: `\A N \in Nat : \EE s : Stut(N, s)` | PROVED WITH PROPOSED RULE OMITTED | 67 / 6 |
| HourEE!HidesMinute: `Spec /\ WF_h(Next) => \EE m : HM(m)!Spec /\ WF_<<h,m>>(HM(m)!Next)` | PROVED WITH PROPOSED RULE OMITTED (through Stutter) | 37 / 2 |
| HourEE!Converse: `(\EE m : HM(m)!Spec) => Spec` | PROVED | 6 / 1 |

### What is reproduced from the paper, and what is not

Paper: Lamport & Merz, "Auxiliary Variables in TLA+".

- **4.1-4.2, one prediction: complete for SendInt.** `SpecP` is that of SendInt1P, including `p' = p` on `Rcv`; this needs the guard `C` of the rule. Proved: condition (4.9), `Spec <=> \EE p : SpecP`, the refinement, and the hidden equivalence. The general claim, for an arbitrary `Spec`, stays in the trusted rule.
- **4.3, arrays: the refinement SendSetUndo => SendSet** for finite `Data`. Difference: my `p` has the constant domain `Data`, the paper's has the changing domain `y`. `p[d]` predicts the next removal of `d`, even before `d` is chosen. This is simpler and enough for the refinement. `\EE p : SpecUP <=> SpecU` in the paper's form is not proved.
- **4.4, module Prophecy (`DomInj`, `PredDom`, sequences): not reproduced.** Suggested encoding, not tried: number the items with a history variable and use an array indexed by the numbers. The index set is then `Nat`, so this needs the array rule.
- **5, stuttering**: Hour => HourMin, modulo the missing rule; I added fairness. The paper's module Stuttering (records, general well-founded sets) is not used; a counter in `Nat` replaces it.
- **5.4, infinite stuttering**: one instance is proved (HaltForever), for a specification in which `x` changes at most once.

### Can one variable hold a function of predictions?

Yes, and the side conditions allow `f[m]` in the prediction, but all the predictions are used and renewed together.

- LossyBatch: one step decides the fate of a whole batch. A single EEProphecy with `Pi = [Msg -> {"ok","lost"}]` is enough.
- SendSetUndo: elements are consumed at different steps. EEProphecy accepts the function-valued prediction (`NegArray!A2`), but the first use of any element redraws all of them, so the refinement mapping is wrong (`NegArray!A3`). Counter-model: `u = {a,b}`, `p` all "send"; `a` is sent and `p'[b] = "undo"`; the abstract set loses `b` as well.
- Building the array from single predictions works for finite sets. The induction hypothesis is itself a formula `\EE p : ...`.

## The missing stuttering rule

**Direction.** The coarse specification (one step) implements the fine one (several steps) only if the extra steps leave the visible variables unchanged. If the intermediate state is visible, the implication is false (control N4).

**Attempt with the present rules.** EEClock gives a boolean that changes infinitely often, but nothing makes it change *between* two changes of `x`. The step that resists is `[t' = ~t]_t => [t' = ~t /\ (t \/ x' = x)]_<<t,x>>` (NegControls, NT1). A history variable driven by the clock does count down while `x` stutters, but a change of `x` interrupts it; it cannot delay the change. That weaker counter is ClockCountdown!Countdown.

**Why no combination can work (hand argument).** Read `\EE x : F` as "values can be assigned to x on the same sequence of states, without inserting any". EEIntro, EEElim, AAIntro, AAElim, EEHistory and EEProphecy are sound for this reading, since none of their constructions inserts a step. So is EEClock: flip `t` at every index of the sequence. PTL and action reasoning do not look inside `\EE`. So everything provable today is true under this reading. Hour => HourMin is not: take a behavior in which `h` changes at every step. The argument covers any theorem that needs a stuttering step between two consecutive visible steps.

**Smallest rule** (one use, OMITTED, in `StutterPace.tla`):

    EEPace.  The goal is
           \EE t : /\ t = FALSE
                   /\ [][t' = ~t /\ (t \/ v' = v)]_<<t, v>>
                   /\ []<><<t' = ~t>>_t
    where v is a state function that does not mention t.  No premise.
    (t changes at every step; v changes only when t goes from TRUE to
    FALSE, so every change of v is preceded by a stuttering step.)

Soundness: replace each state by two copies, with `t = FALSE` then `t = TRUE`. The result is stuttering-equivalent to the original. Steps inside a pair leave all other variables unchanged; steps between pairs have `t = TRUE`. `t` changes at every step. The formula is valid, so there is no premise. EEClock follows from it.

What it gives, checked: for every constant `N \in Nat`, a counter that goes from N to 0 before each change of `x`, with `[]<>(s = 0)` (induction on N, using one EEHistory).

**More convenient rule**, which also covers a number of steps that depends on the state (not exercised in a proof):

    EEStutter.  With the usable facts
           f \in Nat      and      [][g \in Nat]_v
    the goal is
           \EE s : /\ s = f
                   /\ [][\/ s = 0 /\ v' # v /\ s' = g
                         \/ s # 0 /\ v' = v /\ s' = s - 1]_<<s, v>>
                   /\ []<>(s = 0)
    f and v are state functions, g an action; s does not occur in f, g, v.
    The two premises may be antecedents of the goal.

Soundness: insert `f` copies of the first state, and after each step that changes `v` insert `g` copies of the state reached, `g` being evaluated on that step; `s` counts the remaining copies. Steps of the original that leave `v` unchanged keep `s = 0`. Each insertion is finite because `g \in Nat`, so all original steps remain and `s = 0` infinitely often. Without `g \in Nat` the rule is unsound: with `g = -1`, `s` never returns to 0 and `v` can change only once. Stuttering *before* an action is obtained through `f` and `g`, as in HourEE (59 and 59). If the number depends on which action comes next, predict that action first with EEProphecy.

**Array rule**, one use, OMITTED, in `SendSetUndoGeneral.tla`:

    EEProphecyArray.  With the usable facts
           Pi # {}   and   [][\A d \in D : C(d) => \E i \in Pi : P(d, i)]_v
    the goal is
           \EE p : /\ p \in [D -> Pi]
                   /\ [][/\ v' # v
                         /\ p' \in [D -> Pi]
                         /\ \A d \in D : IF C(d) THEN P(d, p[d])
                                                 ELSE p'[d] = p[d]]_<<p, v>>
    D and Pi are constants; v, C(d), P(d, i) as in EEProphecy, for each d.

Soundness: `p[d]` at step j is an `i` that satisfies `P(d, i)` at the first step k >= j that changes `v` and satisfies `C(d)`, or any element of `Pi` if there is none. The choices for different `d` are independent and no step is inserted, so `D` may be infinite.

## Proof architecture that worked

1. Hide with parametrised instances (`I2(z) == INSTANCE SendInt2`) and write the auxiliary specification as an operator of its variable.
2. State each rule formula as an operator (`Pred(p)`, `Arr(u, S, p)`) and prove `\EE p : Pred(p)` in one step.
3. Prove the refinement as `ASSUME NEW VARIABLE q, NEW VARIABLE w PROVE SpecP(q) /\ [](w = zbar(q)) => I2(w)!Spec`: ordinary action steps, then PTL. The main theorem is then EEIntro inside EEElim, about 7 lines.
4. Keep hypotheses in implications (`PROVE F(q) => G`), not in `ASSUME`; otherwise PTL cannot use the inner action steps.
5. **Induction over `\EE` formulas works**: `DEFINE Has(n) == \EE s : ...`, prove `Has(0)` and the step, `HIDE DEF Has`, then `BY NatInduction, IsaM("blast")`. Auxiliary variables can thus be stacked a non-fixed number of times. The same technique proves liveness of the countdown, with `Ends(n) == [](... => <>(h = 0))`.
6. When an auxiliary variable is needed to define another, apply the rule to the tuple: EEPace on `<<x, s>>`, EEHistory on `<<<<x, s>>, t>>`.

## Obstacles

| What I wanted / what happened | Workaround | Kind |
|---|---|---|
| Stuttering steps between two visible steps: not derivable (above) | none; EEPace or EEStutter needed | MISSING RULE |
| Array of predictions over an infinite set: EEProphecy refuses the shape; no derivation found, impossibility not shown | finite sets by induction | MISSING RULE |
| `ASSUME NEW CONSTANT N \in Nat` makes PTL treat the scope as "non-[]", so inner action steps are unusable. `ASSUME NEW CONSTANT N, N \in Nat` works. Same in `tlapm-baseline`, so not caused by the new rules. Repro: `probes/ScopeDomain.tla` | write the domain as a separate hypothesis | BACKEND limit |
| A lemma `ASSUME NEW VARIABLE u, NEW CONSTANT d PROVE ...` cannot be used for another constant: PTL matches names, SMT and Isabelle do not instantiate variables. Repro: `probes/Atoms.tla`, P2 | conclude with `\A d`: cite with PTL, then instantiate in a second step with the operator hidden (P2c) | BACKEND limit |
| `\EE s : A /\ B` and the same formula as a bulleted list are different atoms for PTL and the other backends, although the EE rules identify them. Repro: `probes/Atoms.tla`, P1, P1b | use one definition everywhere, or EEElim + EEIntro (P1c) | BACKEND limit |
| `FiniteSetTheorems` does not load with the default parser: it needs module `Functions`, absent from the installation. `FS_Induction` is therefore unavailable | "finite" stated as `Data = {enum[i] : i \in 1..N}` | MISSING THEORY (packaging) |
| `All N obligations proved` is printed for HourEE although a theorem it uses, in an instantiated module, has an OMITTED step. `--strict` exits with code 11 on StutterPace itself but 0 on HourEE | run `--strict` on every module used | ERGONOMICS |
| `=>` indented more than the last bullet of a `/\` list becomes part of that bullet; the EEIntro refusal prints the whole expanded sequent, where this is hard to see | put `=>` to the left of the bullets | ERGONOMICS |
| SANY rejects a user operator named `Force` (defined in TLAPS); the default parser accepts it | rename | PARSER |

One modelling error of mine was caught by the tool. My first construction of the N+1 counter forgot that the clock keeps ticking when `x` is quiet; the action step failed, and it was false.

## Negative controls

Results are the same with both parsers. In NegControls 11 of 76 obligations fail; every theorem in it has at least one.

| Control | Counter-model | Where it fails |
|---|---|---|
| N1 prophecy over a possibly empty set `S` | `S = {}`, `x` constant | EEProphecy: "the fact S # {} is not among the usable facts"; N1b: the step `S # {}` |
| N2 prediction in `{0,1}` for `x' \in Nat` | `x = 0, 2, 2, ...` | rule step accepted; its premise `x' \in Nat => \E i \in {0,1} : x' = i` fails |
| N2b prediction kept after use (`p' = p`) | `x = 0, 1, 2, 2, ...` | EEProphecy: "must have exactly one conjunct p' \in Pi" |
| N3, N3b "stuttering" variable with `x' # x` at every tick | `x` constant | EEClock: wrong form; by hand: the step `Forced(u)` (LS4) |
| N3c `x' = x + 1 /\ s' = s + 1` | `x = 0, 5, 5, ...` | EEHistory: "not of the form v' # v /\ s' = g" |
| N4 intermediate state visible, *with EEPace granted* | `<<0,0>>, <<1,1>>, <<1,1>>, ...` | the action step of the refinement |
| N5 hidden `Q(n) == <>(x # n)` instantiated by the variable `x` (probe of the induction technique) | `x = 0, 1, 1, ...` | the step `Q(x)`: not instantiated, as it should be |
| NegHour: HidesMinute without fairness of the hour clock | `h` stops, the minute cannot pass 59 | 1/47: the `WF` step (LS4) |
| NegUndo: array whose used predictions are kept | the same `d` is sent, then chosen again and undone | 3/211: EEProphecy refusal and the merging step |
| NegArray!A3: function-valued single prediction for SendSetUndo | above | 2/25: A3 (timeout), and A1, which is true but has the wrong shape for the rule |

NT1 and NT1b in NegControls are not negative controls: they are true statements (EEPace itself) that the present rules cannot prove.

## Suspected soundness problems

None. Limits of this statement: the controls above are the only attempts made here, and the soundness of EEPace, EEStutter and EEProphecyArray, as well as the impossibility argument, are hand arguments.

## What a user would need next

1. **EEPace**, as an extension of EEClock: the smallest change that makes stuttering variables available. **EEStutter** if users should not have to do the induction, and for counts that depend on the state.
2. **EEProphecyArray**, for the paper's arrays over arbitrary sets and as the basis for sequences.
3. PTL: treat the domain of a declared constant as a rigid fact.
4. The same normal form for `\EE` atoms in the backends as in the rule checker, and instantiation of a cited lemma that has both variable and constant parameters.
5. A library module with `Stutter` and `FinitePredictions` in general form, and `Functions.tla` shipped with the library.
