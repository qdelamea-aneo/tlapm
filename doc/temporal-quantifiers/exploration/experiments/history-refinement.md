# Experiment 1: refinement with a history variable, and recovering properties

Directory: `/home/user/ee-work/experiments/history-refinement/`. Runner: `run.sh File.tla [--parser sany]`; per-theorem statistics: `python3 -I stats.py`.
Binary: `/home/user/ee-work/run-exp/tlapm`, `--cleanfp --toolbox 0 0`.

All the positive theorems asked for are proved with both parsers, without `OMITTED`. None of the false variants is provable. No soundness problem was found.

## 1. Results

Last line of the output, final run, fingerprints erased:

| Module | Content | default parser | `--parser sany` | wall time (default / sany) | rule steps |
|---|---|---|---|---|---|
| `MinMaxRefine` (+ `MinMax1`, `MinMax2`) | (a) | `All 287 obligations proved` | `All 287 obligations proved` | 18.6 s / 20.7 s | 9 |
| `MinMaxProps` | (b) | `All 102 obligations proved` | `All 102 obligations proved` | 3.5 s / 5.2 s | 3 |
| `QueueLog` (+ `Queue`, `Log`) | (c) | `All 98 obligations proved` | `All 98 obligations proved` | 2.1 s / 4.0 s | 7 |
| `QueueProps` | (b) for (c) | `All 83 obligations proved` | `All 83 obligations proved` | 6.3 s / 8.1 s | 1 |
| `NegQueue` (controls) | (d) | `13/86 obligations failed` | `13/86 obligations failed` | 12.7 s / 15.6 s | - |
| `NegMinMax` (controls) | (d) | `5/29 obligations failed` | `5/29 obligations failed` | 35.7 s / 38.5 s | - |

Obligation counts are those of tlapm: 210 of the 570 positive obligations went to a backend or a rule, the other 360 are trivial.
Wall time was measured per module, not per theorem.

Top-level theorems. "Lines" and "obligations" are those of the theorem itself, without its lemmas. `v` stands for `ASSUME NEW VARIABLE v PROVE`.

| Theorem | Statement | Status | Obl. | Rule steps | Lines | Backends |
|---|---|---|---|---|---|---|
| `MinMaxRefine!AddHistory` | mi, ma: `Spec2(mi,ma) => \EE g : SpecH(mi,ma,g)` | PROVED | 15 | EEHistory, EEElim, EEIntro | 9 | LS4, SMT |
| `MinMaxRefine!DropHistory` | mi, ma: `(\EE h : SpecH(mi,ma,h)) => Spec2(mi,ma)` | PROVED | 6 | EEElim | 4 | LS4 |
| `MinMaxRefine!RefH` | mi, ma, h: `SpecH(mi,ma,h) => Spec1(h)` | PROVED | 12 | 0 | 12 | LS4, SMT |
| `MinMaxRefine!Refines` | `(\EE mi, ma : Spec2(mi,ma)) => \EE y : Spec1(y)` | PROVED | 18 | 2 EEElim, EEIntro | 9 | LS4 |
| `MinMaxRefine!RefinesBack` | `(\EE y : Spec1(y)) => \EE mi, ma : Spec2(mi,ma)` | PROVED | 9 | EEIntro (state functions), EEElim | 7 | LS4 |
| `MinMaxRefine!SameVisibleBehaviors` | the equivalence of the two hidden specifications | PROVED | 3 | 0 | 2 | SMT |
| `MinMaxProps!HighProps` | `HighSpec => SafeProp /\ LiveProp` | PROVED | 7 | EEElim | 4 | LS4 |
| `MinMaxProps!LowProps` | `LowSpec => SafeProp /\ LiveProp` | PROVED | 3 | 0 | 2 | SMT |
| `MinMaxProps!LowPropsOpen` | mi, ma: `Spec2(mi,ma) => SafeProp /\ LiveProp` | PROVED | 8 | EEIntro | 6 | SMT |
| `MinMaxProps!Recovered` | mi, ma: `Spec2(mi,ma) => []Ordered(mi,ma)`, through h | PROVED | 13 | EEElim | 7 | LS4, SMT |
| `MinMaxProps!FairnessH` | formula (3.3) of the paper: `WF_vars(Respond)` and `WF_varsH(RespondH)` are equivalent under the safety part of `SpecH` | PROVED | 10 | 0 | 11 | LS4, SMT |
| `QueueLog!AddHistory` | q: `Q(q)!Spec => \EE h : SpecH(q,h)` | PROVED | 21 | EEHistory, EEElim, EEIntro | 17 | LS4, SMT |
| `QueueLog!DropHistory` | q: `(\EE h : SpecH(q,h)) => Q(q)!Spec` | PROVED | 7 | EEElim | 5 | LS4, SMT |
| `QueueLog!Refines` | `(\EE q : Q(q)!Spec) => \EE log, pos : L(log,pos)!Spec` | PROVED | 16 | EEIntro (state functions), 2 EEElim | 10 | LS4 |
| `QueueProps!HighProps` | `(\EE log, pos : L(log,pos)!Spec) => NoInvention /\ Delivery` | PROVED | 7 | EEElim | 4 | LS4 |
| `QueueProps!LowProps` | `(\EE q : Q(q)!Spec) => NoInvention /\ Delivery` | PROVED | 3 | 0 | 2 | SMT |

What was changed or assumed, so that nothing is hidden:

- **Fairness was added to Lamport's modules.** `MinMax1` and `MinMax2` got `Fair == WF_vars(Respond)`, `En == ENABLED <<Respond>>_vars` and `LSpec == Spec /\ Fair`. All theorems are about `LSpec`. The paper's safety-only refinement was also proved (the R4 modules with the rule steps filled in, 155 and 107 obligations, both parsers); those copies were not kept.
- **Lamport's unproved `THEOREM Spec => M!Spec` was removed from `MinMax1`.** `RefinesBack` proves its hidden form, with fairness.
- **`SafeProp` has a hypothesis.** It reads `Different => [](x \in {Lo, Hi} => [](x # Both))`. The modules assume only that the four answers are not integers. Without the hypothesis the property is false (control M2).
- **Assumptions of the modules.** `Dis` is Lamport's. `QueueLog` assumes `none \notin Data`, which is part of my example.

Properties: `LiveProp` says that every input is answered. `NoInvention` is `\A d \in Data : [](in # d) => [](out # d)`. `Delivery` is `\A d \in Data : (in = d) ~> (out = d)`, proved by induction on the number of missing deliveries.

### Why the second example needs a history variable
`Queue` keeps only undelivered values; `Log` keeps all values sent and a position. After sending and delivering `d` once, and after doing it twice, the low-level state `<<in, out, q>>` is `<<d, d, <<>>>>` in both cases, but the log is longer. So `log` is not a function of the low-level state. This argument is by hand, not machine-checked.
The mapping is `log <- h`, `pos <- Len(h) - Len(q)`, and the inductive invariant states that `q` is the suffix of `h` of length `Len(q)`.

## 2. Proof architecture that worked

1. Put each specification in its own module, with `Fair == WF_vars(A)` and `En == ENABLED <<A>>_vars`. Instantiate it with the hidden variables as parameters: `Q(q) == INSTANCE Queue`.
2. Define `Rec(q,h)`, the exact shape accepted by EEHistory, and `SpecH(q,h)`, the shape you want to reason about.
3. Prove all lemmas for `ASSUME NEW VARIABLE q, NEW VARIABLE h PROVE ...`, always as an implication and never with a specification in the ASSUME.
   - `InvH`: `SpecH(q,h) => []Inv(q,h)`.
   - `Ref`: `SpecH(q,h) /\ [](log = h) /\ [](pos = posbar(q,h)) => L(log,pos)!Spec`.
4. `Refines` is then pure glue: eliminate `q`, add `h`, eliminate `h`, introduce the high-level variables.
5. Fairness needs two action-level facts: `L(..)!En => Q(q)!En` (with `ExpandENABLED`), and low-level fair step => high-level fair step. PTL does the rest.

Recovering a property:

```
THEOREM HighProps == (\EE y : High(y)) => Prop
<1>1. ASSUME NEW VARIABLE y PROVE High(y) => Prop   BY HighLemma, PTL
<1>. QED BY <1>1, EEElim
THEOREM LowProps == (\EE q : Low(q)) => Prop
BY Refines, HighProps
```

**How much is boilerplate.** Transferring a property costs 6 lines and one rule step, whatever the property is. The one-time glue (`AddHistory`, `DropHistory`, `Refines`) is 32 lines out of 108 in `QueueLog`; the invariant and refinement lemmas are 40 lines. Lemmas `AddRec` and `DropRec` add 12 lines to the 22 of glue in `MinMaxRefine`. Everything in the glue except the step "`Rec` and `Next` give `NextH`" is the same in both examples.

## 3. Obstacles

| # | What I wanted | What happened | Workaround | Kind |
|---|---|---|---|---|
| 1 | Cite `LEMMA StepInv == ASSUME NEW VARIABLE h, Inv(h), [NextH(h)]_v PROVE Inv(h)'` for the implication about h | SMT, Zenon and Isabelle fail while `Inv` and `NextH` are folded (`probes/Cite.tla`). This broke 2 steps in each R4 module, which that study reports as proved with the older binary | Add `PTL` to the BY, or unfold the definitions | BACKEND limit |
| 2 | `ASSUME NEW i \in Int` around a temporal proof | PTL treats all steps below as non-`[]` and fails (`probes/Box.tla`). Same with the unmodified tlapm; upstream issue 338 | `ASSUME NEW i, i \in Int` | BACKEND limit (known) |
| 3 | In `SpecH`, write `WF_(I2(mi,ma)!vars)(I2(mi,ma)!Respond)` | PTL does not relate it to the instance's own `WF`, which is stored expanded; the 2 lemmas AddRec and DropRec fail with a bare `false` | Define `Fair` in the module, use `I2(mi,ma)!Fair` | BACKEND limit |
| 4 | EEElim with a lemma that has more variables: `BY DropRec, EEElim`, with DropRec about mi, ma, h | Refused: "the fact declares 3 variables, the quantifier binds 1" | A local step that restates the lemma for h only, `BY DropRec, PTL` | ERGONOMICS |
| 5 | EEIntro from the fact `A => F(v)` for the goal `A => \EE h : F(h)` | Refused: the conjuncts of F(v) must be usable facts (`probes/Probe.tla`, P1) | `ASSUME A PROVE \EE h : F(h)`, derive F(v), then EEIntro (3 extra lines) | side condition incomplete |
| 6 | Eliminate `\EE q : \EE h : F` with one fact on q and h | Refused, although `\EE q, h : F` is accepted (P8) | Eliminate one variable at a time | side condition incomplete |
| 7 | Cite a lemma about `log, pos` for variables named otherwise | PTL fails, SMT too (P6) | Use the same names everywhere | ERGONOMICS (documented) |
| 8 | The paper's History Variable theorem in one step: `Spec => \EE h : SpecH(h)` | Not a goal EEHistory accepts (P4) | Derive it from `Rec`: 16 to 17 lines, once per specification | MISSING RULE (derived rule, not needed for completeness) |

`EEHistory` without `v' # v` (P5) and a leading fact before `NEW VARIABLE` (P7) are refused as announced; they were never needed.

Parsers: no proof had to be changed for SANY. The habit that avoids trouble is to give an eigenvariable a name different from every declared variable and every bound variable in scope.

Messages: the rule checker's messages were precise enough to fix each refusal at once, but they print the fully expanded formulas, which hides the useful sentence at the end. PTL failures say only `false`; the `(* non-[] *)` marks in the printed obligation are the only hint for obstacle 2.

## 4. Negative controls

Each false theorem fails with both parsers, at the step marked `FAILS` in the source and at no other. Two steps in `NegQueue` are marked `OMITTED` because they are irrelevant to the test.

| Control | False claim | Where it fails | Counter-model |
|---|---|---|---|
| N1a | history variable whose update also requires `Len(h) < 2` | step simulation, SMT | send three values |
| N1b | the same constraint inside the EEHistory goal | EEHistory: "not of the form v' # v /\ h' = g" | as N1a |
| N1c | update `h' = Append(h', in')` | EEHistory: "h occurs under a prime ..." | any step |
| N2a | mapping `pos <- Len(h)` | step simulation, SMT | the first Send changes pos |
| N2b | mapping without history, `log <- q, pos <- 0` | step simulation, SMT | Deliver shortens log |
| M1 | mapping `y <- {mi, ma} \cap Int` | step simulation, SMT timeout | mi = 1, ma = 3, input 2 |
| N3a, N3b, M3 | a property of the hidden variable, stated about a variable of the context | N3a: EEElim, "the conclusion of the fact mentions its variables"; N3b, M3: the lemma itself | context variable never in the type |
| M2 | `SafeProp` without `Different` | lemma, PTL | Both = Hi |
| N4a, N4b, N4d, M4, M5 | exposing a hidden variable: `(\EE r : S(r)) => S(q)` and variants | the lemma, or PTL | arbitrary q or h |
| N4c | `(\EE r : S(r)) => \AA r : S(r)` | EEElim refuses the inner step | arbitrary r |
| N5 | high-level fairness without low-level fairness | PTL | send once, then stutter |
| N6 | EEElim with the assumption `in' # in` in scope | EEElim: "not invariant under stuttering" | first step is a Send |

A failing proof attempt is weaker evidence than a refutation. N1b, N1c, N3a, N4c and N6 are refusals by the rule checker, the direct test of the rules. The others show that the ordinary obligations do not go through; their counter-models are by hand and were not checked with TLC.

## 5. Suspected soundness problems

None. Additional probes, all false and all unproved:
- `probes/Shadow.tla`: an eigenvariable with the name of a declared variable (default parser only; SANY rejects the file).
- `probes/Coal.tla`: `\EE` formulas that differ in a parameter, given to SMT or PTL, including `x = y` assumed only for the current state. The one valid statement of that file (equal rigid parameters) is proved.

This is a user's check on two examples, not an audit of the rules.

## 6. What a user would need next

1. A derived rule or documented template for `Spec => \EE h : SpecH(h)` (obstacle 8).
2. EEElim, EEIntro and AAIntro accepting a cited lemma with extra variables, instantiated by name as PTL does (obstacle 4), and EEIntro accepting `A => F(v)` (obstacle 5).
3. The user-written `WF_(I!vars)(I!A)` recognised as the instance's own (obstacle 3).
4. A documentation page with the five points of section 2, the `NEW i, i \in S` idiom, and the advice to add `PTL` when citing a lemma about a variable. `QueueLog` and `QueueProps` are short enough to ship as the example.

Not attempted: the converse refinement `Log => Queue`; specifications with quantified subactions (`\E i \in S : A(i)`), where the EEHistory update needs a CHOOSE; larger specifications.
