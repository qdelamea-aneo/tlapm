# Experiment 2 — Machine closure with `\EE` / `\AA` in tlapm

Tool: `/home/user/ee-work/run-exp/tlapm` (experimental branch). Directory: `/home/user/ee-work/experiments/machine-closure/`.
Tags: **[RUN]** = executed with the tool, result quoted; **[ARG]** = hand argument, not machine-checked.

Bottom line. Every theorem I set out to prove is proved, with no `OMITTED`, no `AXIOM`, with both parsers: 12 modules, 1096 obligations, 117 rule steps [RUN].
This includes machine closure in both directions (`S <=> C(S /\ L)`), a two-variable specification with weak fairness on one action, strong fairness, a generic theorem instantiated three times, and five proofs that a pair is **not** machine closed.
One soundness problem was found; it needs the default parser and a level-incorrect `INSTANCE` (section 5).
The cost of a proof is dominated by glue that the tool should not require (sections 3 and 7).

## 1. Results

Closure of `F` at `x`, with the cut variable of note T5:

    Cut(b)  == b = TRUE /\ [][b = TRUE /\ b' = FALSE]_b /\ <>(b = FALSE)
    CL_F(x) == \AA b : Cut(b) => \EE y : F(y) /\ [](b => y = x)

All statuses below are **PROVED** with both parsers. "Obl." = obligations of the theorem + of its supporting lemmas. "Rules" = number of `\EE`/`\AA` rule steps. "Lines" = proof lines of the theorem + of its lemmas. Backends: SMT for every action-level step, ls4 (PTL) for every temporal step, `ExpandENABLED` + SMT for enabledness; Zenon and Isabelle were never needed.

| Module (obligations, wall time default / sany) | Theorem | Statement | Obl. | Rules | Lines |
|---|---|---|---|---|---|
| `CounterMC` (172; 0.7–1.4 s / 1.3–3.0 s) | `MachineClosed` | `S(x) => CL(x)`, `S == x=0 /\ [][x'=x+1]_x`, `L == WF_x(x'=x+1)` | 31+21 | 6: EEClock, EEHistory, EEIntro, 2 EEElim, AAIntro | 23+20 |
| | `ClosureSafe` | `CL(x) => S(x)` (S is a safety property) | 45+32 | 8: EEClock, 2 EEHistory, AAElim, 4 EEElim | 24+44 |
| | `MachineClosure` | `S(x) <=> CL(x)` | 4 | 0 | 2 |
| | `MachineClosed2` | `S(x) => CL2(x)` with `L2 == []<><<TRUE>>_x` (legal form of `[]<>(x' # x)`), derived from `MachineClosed` by monotonicity | 28+11 | 4: AAElim, EEElim, EEIntro, AAIntro | 20+6 |
| `ProdConsMC` (66; 0.4–1.0 s / 0.9–2.0 s), extends the plain spec `ProdCons` | `MachineClosed` | `Safe => CL(p,q)`; two variables, `Next == Put \/ Get`, `Fair == WF_<<p,q>>(Get)`; direct proof | 41+25 | 8: EEClock, 2 EEHistory, EEIntro, 3 EEElim, AAIntro | 33+37 |
| `TwoCountersMC` (62; 0.5–0.9 s / 1.0–1.7 s) | `MachineClosed` | two always-enabled actions, `L == WF(IncP) /\ WF(IncQ)`; clock used as scheduler | 35+27 | 8 | 27+43 |
| `FairMC` (161; 0.8–1.3 s / 1.3–3.2 s), generic: `CONSTANTS Init(_), Next(_,_), A(_,_)`, `ASSUME A => Next` | `MachineClosed` | `S(x) => CL(x)` for `S == Init(x) /\ [][Next(x,x')]_x` and **both** `WF_x(A)` and `SF_x(A)` | 31+24 | 6 | 25+28 |
| | `ClosureSafe` | `CLS(x) => S(x)` (closure of S alone) | 45+28 | 8 | 26+40 |
| | `MachineClosure`, `MachineClosureAA` | `S(x) <=> CL(x)`; closed form `\AA x : S(x) <=> CL(x)` | 5+20, 3 | 4 (lemma `Weaken`), 1 AAIntro | 4+16, 2 |
| | `EnabledAct`, `Fairness` | `ENABLED <<Act(z)>>_z <=> En(z)`; `LW(z) <=> WF_z(Act(z))`, `LS(z) <=> SF_z(Act(z))` | 2, 3 | 0 | 4, 4 |
| `FairMC2` (65; 0.4 s / 0.9 s), generic | `MachineClosed` | weak fairness of TWO subactions | 28+26 | 6 | 22+34 |
| `FairSF2` (82; 0.9 s / 1.4 s), generic | `MachineClosed` | **strong** fairness of TWO subactions (scheduler with memory) | 29+42 | 6 | 23+64 |
| `CounterFair` (54; 0.5–0.8 s / 1.2–2.2 s) | `MachineClosed` | the counter, by instantiating `FairMC` | 36+18 | 5: 2 AAElim, EEElim, EEIntro, AAIntro | 24+15 |
| `ProdConsFair` (107; 1.2–1.8 s / 1.9–3.7 s) | `MachineClosedWF`, `MachineClosedSF` | producer/consumer with `WF(Get)`, resp. `SF(Get)`, by instantiating `FairMC` on pairs | 18+71 each | 3 + 6 (lemma `Both`) | 17+85 |
| `ToggleSF` (79; 1.0–1.1 s / 1.7–3.3 s) | `MachineClosed` | two variables, two actions, `SF(Fire)` where `Flip` disables `Fire` (SF strictly stronger than WF), by instantiating `FairMC` | 48+31 | 7: 2 EEIntro, 2 EEElim, 2 AAElim, AAIntro | 38+48 |
| `CutPoint` (46; 0.2–0.4 s / 0.7–1.6 s), generic: `CONSTANT D(_)` | `CutAt`, `CutAtAA` | `<>D(x) => \EE b : Cut(b) /\ <>(b /\ D(x))` | 24+19, 3 | 5, 1 | 16+20, 2 |
| `NotMachineClosed` (202; 1.7–2.3 s / 2.4–4.1 s) | `NotMC1` | `S(x) => ~CL1(x)`, `L1 == <>(x = -1)` | 30+11 | 4: 2 AAElim, 2 EEElim | 18+7 |
| | `NotMC2` | `S(x) /\ <>(x # 0) => ~CL2(x)`, `L2 == []<>(x = 0)` | 32+15 | 4 | 18+11 |
| | `NotMC3` | `S(x) /\ <>(x > 99) => ~CL3(x)`, `L3 == WF_x(x > 99 /\ x' = x-1)` (Specifying Systems (8.40)) | 32+18 | 4 | 18+13 |
| | `NotMC4` | `S4(x) => ~CL4(x)`, Lamport 2020: `x \in {1,2} /\ [][x' = x+x]_x`, `<>(x = 17)` | 30+8 | 4 | 18+5 |
| | `NotMC5` | `S5(x) /\ <>(x = 2) => ~CL5(x)`: dead end 2; `L5 == []<><<Back>>_x` | 32+6 | 4 | 18+7 |

Exact last lines, final run of `check-all.sh` [RUN]:

    CounterMC          default: [INFO]: All 172 obligations proved.   sany: [INFO]: All 172 obligations proved.
    ProdCons           default: [INFO]: All 0 obligation proved.      sany: [INFO]: All 0 obligation proved.
    ProdConsMC         default: [INFO]: All 66 obligations proved.    sany: [INFO]: All 66 obligations proved.
    TwoCountersMC      default: [INFO]: All 62 obligations proved.    sany: [INFO]: All 62 obligations proved.
    FairMC             default: [INFO]: All 161 obligations proved.   sany: [INFO]: All 161 obligations proved.
    FairMC2            default: [INFO]: All 65 obligations proved.    sany: [INFO]: All 65 obligations proved.
    FairSF2            default: [INFO]: All 82 obligations proved.    sany: [INFO]: All 82 obligations proved.
    CounterFair        default: [INFO]: All 54 obligations proved.    sany: [INFO]: All 54 obligations proved.
    ProdConsFair       default: [INFO]: All 107 obligations proved.   sany: [INFO]: All 107 obligations proved.
    ToggleSF           default: [INFO]: All 79 obligations proved.    sany: [INFO]: All 79 obligations proved.
    CutPoint           default: [INFO]: All 46 obligations proved.    sany: [INFO]: All 46 obligations proved.
    NotMachineClosed   default: [INFO]: All 202 obligations proved.   sany: [INFO]: All 202 obligations proved.

Nothing is "default-parser only". What SANY forced on the text: parameters of definitions must not have the names of declared variables (`S(m,n)` in a module declaring `p, q`); an eigenvariable must not have the name of a variable bound in a formula of its own scope (hence `g` for the witness of `\EE y`).

Not proved, not attempted: fairness of a countable family of actions; the converse `CL => S` for the two-variable specifications stated in their own variables (it is proved for the counter and generically in `FairMC`); the `-+->` formula of T5 §2.2; a `Spec`-level statement over an unmodified `INSTANCE` (blocked, O3).

Files: the 12 modules; `check-all.sh` (final run); `stats.py`, `stats.txt` (table data); `negative.sh` + `negative/` (attempts that must fail); `mutations.sh` + `mut/` (sanity mutations that must fail); `mutate.sh`; `probes/` (small files behind each obstacle; several are expected to fail).

## 2. (a) Is `S(x) => CL_{S /\ L}(x)` machine closure?

Claim [ARG]. Let `F` be a TLA formula whose free flexible variables are exactly the tuple `x`, and `b`, `y` fresh. Then `sigma |= CL_F(x)` iff every **nonempty** finite prefix of `sigma` (projected on `x`) can be extended to a behavior satisfying `F`.

Semantics used: `sigma |= \EE v : G` iff there are `rho`, `tau` with `rho` stuttering-equivalent to `sigma` (on whole states), `tau` equal to `rho` except for `v`, and `tau |= G`; `\AA` is the dual.

- **Shape of a cut.** `Cut(b)` forces `b` to be `TRUE` on the first `n` states and `FALSE` afterwards, with `1 <= n < infinity`: the first conjunct gives `n >= 1`, the box says the only change is `TRUE -> FALSE`, the diamond gives `n` finite. Non-Boolean values of `b` are excluded.
- **(=>)** For the prefix of length `n >= 1`, take `rho = sigma` and `b = TRUE` exactly on the first `n` states. `\EE y` yields `tau'`, a `y`-variant of a stuttering variant `rho'` of that behavior. The last `TRUE` state and the first `FALSE` state differ in `b`, so removing stuttering does not merge them: the `b`-part of `rho'` is stuttering-equivalent, as a finite sequence, to the `b`-part before. On it `y = x`. So the `y`-behavior satisfies `F` and starts with a finite sequence `alpha` stuttering-equivalent to the prefix `pi`. Replacing `alpha` by `pi` gives a stuttering-equivalent behavior; `F` is invariant under stuttering; hence `pi` itself extends to a behavior of `F`.
- **(<=)** Let `tau` be a `b`-variant of a stuttering variant of `sigma`, with `Cut(b)`. Its `b`-part is stuttering-equivalent to some nonempty prefix of `sigma`; that prefix extends to a behavior `omega` of `F`. Define `y` on `tau` pointwise: `x` on the `b`-part, then the rest of `omega`. No extra stuttering is needed.
- **Prefixes ending in the middle of stuttering.** `\AA b` ranges over cuts of all stuttering variants, so `b` may fall between two equal `x`-states, or together with a change of `x`. Both give prefixes that are stuttering-equivalent to genuine prefixes of `sigma`, and extendability to a behavior of a stuttering-invariant `F` does not distinguish them. No gap.
- **`b` falls at the very first step.** This is the prefix of length 1: `CL_F` demands a behavior of `F` that starts in the first state of `sigma`. It is the smallest case tested.
- **Empty prefix.** Never tested (`b = TRUE` initially). Conjoining Specifications lets the empty prefix satisfy every formula; Specifying Systems requires `F` satisfiable. The two differ only if `F` is unsatisfiable. For machine closure this is immaterial: if some behavior satisfies `S`, its length-1 prefix already forces `S /\ L` satisfiable; otherwise both sides hold vacuously.

Conditions and gaps, each real:

1. **`S` must be a safety property.** `S => C(S /\ L)` alone is "L adds no safety constraint", not `C(S /\ L) = S`. The converse can be proved in the tool: `ClosureSafe` (counter, and generically in `FairMC`) gives `S <=> CL`. For `Init /\ [][Next]_v` it always holds; for an `S` with hidden variables it may not, and the user must prove it.
2. **All free variables of `S` and `L` must be replaced.** A variable left uncopied makes the "extension" use the actual future of that variable. With the default parser nothing warns about it; `FairMC` avoids it because its parameters are CONSTANT operators, provided the instantiation is level-correct (see section 5).
3. **`F(y)` must be the specification "with y for x".** A specification written over declared variables has no such form. I restate it with parameters and prove that the restatement is the original for the declared variables (`ProdConsMC`, lemma `Faithful`, 1 obligation). The same parametrised definition is then used for `y`, so nothing is left to trust but that text.
4. **The argument above is by hand.** What the tool adds as evidence: on the counter `CL` is proved equivalent to `S`; five pairs that are not machine closed are *proved* not to satisfy the formula (`NotMC1`–`NotMC5`); `F => C(F)` is provable (`probes/Ext.tla`, `Ext2`). A formulation that were vacuous, or too strong, would have failed one of these.
5. **Trust base.** The rules are checked by tlapm's own rule checker, not by Isabelle; EEHistory and EEClock are axioms; the backends see `\EE`/`\AA` formulas as opaque atoms (checked: `probes/Alpha.tla`, only alpha-renaming is proved).

## 3. Proof architecture that worked

Advice to a user, in the order in which the proof is written.

1. **Witness.** `y` copies `x` while `b` holds; afterwards it performs the fair action whenever it is enabled, else stutters. It is a history variable over `v = <<x, b, t>>` where `t` is a clock: `h' = IF b' THEN x' ELSE Nxt(h)`. The clock is necessary, since `x` may stop for ever. With two always-enabled fair actions, schedule on the clock value (`IF t THEN .. ELSE ..`). With two strongly fair actions, the history variable is a pair `<<state, last action>>` and the witness is the state function `hr[1]` (`FairSF2`).
2. **Core lemma, no quantifier.** `ASSUME NEW VARIABLE b, t, h PROVE S(x) /\ Cut(b) /\ Clock(t) /\ Rec(b,t,h) => S(h) /\ L(h) /\ [](b => h = x)`. Its proof is five to fifteen action-level steps closed by SMT and one PTL step. Pattern: an invariant with `b => h = x`; `NextAll` = conjunction of the three boxed actions; "every step is a step of the specification for `h`"; "`~b` is stable"; "a clock step with `~b` and the action enabled is a step of the action"; for SF also "enabled stays enabled, or the action is taken".
3. **Fairness without `ENABLED` when possible.** If the witness takes the action infinitely often, `[]<><<A>>_h` gives WF and SF directly. Otherwise one `ExpandENABLED` step `(ENABLED <<A(h)>>_h) => En(h)`.
4. **Wrapper.** Always the same 20 lines: `EEClock`; `EEElim`; `EEHistory`; `EEElim`; the Core lemma cited with PTL (same variable names as in the lemma); `EEIntro`; `AAIntro`. Write the `\AA` step as `ASSUME NEW VARIABLE b, Cut(b) PROVE \EE y : ...`.
5. **Converse `CL => S`.** The proof chooses the cut: `c` records "x has violated S" (history variable), `b' = b /\ ~c` falls one step later, so that the offending step is inside the prefix. Then `AAElim` on the hypothesis, `EEElim`, and PTL.
6. **Refutation.** Choose a state predicate `D` ("doomed"). `CutPoint` gives a cut whose prefix contains a `D`-state. Then `AAElim`, `EEElim`, and a lemma `S(y) /\ [](b => y = x) /\ <>(b /\ D(x)) => ~L(y)`. 18 lines per pair.
7. **Reuse by INSTANCE.** A generic module with CONSTANT operator parameters and theorems `ASSUME NEW VARIABLE x PROVE ...` can be instantiated (`G == INSTANCE FairMC WITH Init <- .., Next <- .., A <- ..`) and its theorems cited. Export a **closed form** `\AA x : ...` from the generic module; in the client:

        <1>1. \AA z : G!S(z) <=> G!CL(z)   BY Sub, G!MachineClosureAA, PTL
        <1>2. G!S(x) <=> G!CL(x)           BY <1>1, AAElim

   `Sub` is the proof of the instantiated `ASSUME`; without it the step fails, as it must (`cf-noSub` mutation [RUN]).
   The pair `AAIntro` / `AAElim` is also the way to use any lemma about a `NEW VARIABLE` for a variable with another name.
8. **Several variables.** `FairMC` has one variable. For `<<p, q>>`: `EEIntro` with witness `<<p,q>>` gives `x`; apply the theorem; `EEElim` gives `g`; `EEIntro` with witnesses `g[1]`, `g[2]`. The lemma `FromGeneric` needs the invariant `g \in A \X B`.
9. **Keep first-order facts out of temporal scopes.** A step proved under `ASSUME S(x)` is not usable as an invariant by PTL. State such facts in lemmas.
10. **Write `~(a = b)`, never `a # b`, in a fact that PTL must combine with `a = b`.**

What "generic" bought. The reusable lemma exists and was instantiated three times. The obligations left to the user are first-order, as hoped: `Sub` (`\A u, w : A(u,w) => Next(u,w)`), two action steps (`ToGeneric`), about six action steps and one `ExpandENABLED` (`FromGeneric`). The user never writes a witness, an invariant about `b`, or a fairness argument. But the glue is long: `CounterFair` is 70 lines against 85 for the direct proof; `ProdConsFair` is 168 lines against 131 direct. The gain appears only for strong fairness or several actions, where the direct Core lemma is hard (64 lines in `FairSF2`).

## 4. Obstacles

Each: what I wanted / what happened / workaround / kind.

- **O1. `ENABLED` of a declared operator with a primed argument.** Wanted `WF_z(A(z, z'))` for `CONSTANT A(_,_)`. `ExpandENABLED` and `Lambdify` refuse: "The expression that results from applying the declared operator `A` has expression level 2 within the scope of `ENABLED` ... A declared operator cannot be expanded." `ENABLEDaxioms`/`ENABLEDrewrites` fail with "Type.Synthesize: Operator-valued expression is not supported here"; `AutoUSE, ExpandENABLED` aborts tlapm (`Option.No_value`, same in the baseline binary). Workaround: `Act(z) == \E w : w = z' /\ A(z, w)`. BACKEND limit (a CONSTANT operator is Leibniz; replacing `z'` by a bound variable would be sound). `probes/EnC1..8.tla`.
- **O2. tlapm aborts when instantiating a module with a definition whose parameter is under `ENABLED`.** `L(z) == WF_z(...)` or even `L(z) == ENABLED (z' # z)` in the instantiated module: "Declared operator `z` has unknown level ..." then `Assertion failed` at `src/expr/e_action.ml:371` (`:368` in the baseline binary, so not caused by this branch). It also happens without any substitution (`probes/UseC.tla`). This defeats "parametrise everything" + INSTANCE. Workaround: in the generic module define fairness with a constant-level enabledness predicate, `LW(z) == <>[]En(z) => []<><<Act(z)>>_z`, and prove `LW(z) <=> WF_z(Act(z))` there as a theorem (theorem statements do not trigger the abort). BACKEND limit (bug).
- **O3. The fairness formula of an instance is opaque.** Wanted the closure of an unmodified specification module: `\EE y1, y2 : I(y1,y2)!Safe /\ I(y1,y2)!Fair /\ ...` with `I(m,n) == INSTANCE ProdCons WITH p <- m, q <- n`. `I(h1,h2)!Fair` is `<>[]EnabledWrapper(LAMBDA ..) => []<><<..>>`. PTL proves it from `[]<><<I(h1,h2)!Get>>_..` only; any argument that uses "Get is disabled" fails. Even `P!Fair <=> WF_<<p,q>>(P!Get)` fails for a plain `P == INSTANCE ProdCons`. With `ExpandENABLED, PTL` the wrapper becomes `\E q_1, p_1 : ...` while the user's `ENABLED` becomes `\E h1_1, h2_1 : ...`: same formula, other order of the bound variables, different PTL atoms. Workaround: `EXTENDS` the specification, restate it with parameters, prove `Faithful`. BACKEND limit; this is the documented F8, and it is what keeps the statement away from real specification modules. `probes/inst/`.
- **O4. A lemma with operator parameters cannot be applied.** `LEMMA ASSUME NEW CONSTANT P(_), NEW VARIABLE x PROVE [](P(x)) => <>P(x)` is proved, but no backend instantiates it (`probes/SecOrd.tla`: SMT, Zenon, Isabelle fail). INSTANCE is the only route. Parameters that are ACTION or TEMPORAL are excluded by the rules, so "for every liveness property `L`" cannot be stated: the refutation pattern and the monotonicity argument are repeated per example (5 times 18 lines in `NotMachineClosed`). MISSING RULE.
- **O5. Citing the theorem of an instance.** (i) The instantiated `ASSUME` becomes a leading hypothesis, `ASSUME Sub', NEW VARIABLE x PROVE ..`; AAIntro refuses it: "cannot be used: it does not start with NEW VARIABLE declarations" (documented relaxation in progress). (ii) PTL uses such a fact only for a `NEW VARIABLE` of the same name in the context, and **not for a declared module-level `VARIABLE` of the same name** (`probes/ModVar.tla`: `T1` fails, `T3` passes; `probes/Cite.tla`). Workaround: the closed form `\AA x : ..` exported by the generic module, then AAElim (advice 7). SIDE-CONDITION incompleteness for (i), ERGONOMICS for (ii).
- **O6. PTL treats `a # b` and `a = b` as unrelated atoms.** `(y # 7) <=> ~(y = 7)` fails `BY PTL` (`probes/Nm3.tla`, same in the baseline binary). A lemma `y \in Nat => y # -1` could not be used against `<>(y = -1)`. Workaround: `~(y = -1)`. BACKEND limit, and a trap: the failure message gives no hint.
- **O7. Facts proved inside a temporal `ASSUME` scope are "non-[]".** `<3>1. x # 0 => D2(x)  BY DEF D2`, proved without using any assumption, is not usable by PTL as an invariant because the enclosing step assumes `S(x)`. The rule shapes put most of the proof in such scopes. Workaround: lemmas. ERGONOMICS (documented F2; still the main source of failed first attempts).
- **O8. EEIntro refuses a witness variable that occurs in the goal.** `F(x) => \EE y : F(y) /\ [](b => y = x)` with witness `x`: "a witness must be a declared VARIABLE that does not occur in the goal formula". The inference is sound here. Workaround: second form with `[](y = x)`, which costs an `ENABLED` computation to move fairness from `x` to `y` (`probes/Ext.tla`). SIDE-CONDITION incompleteness.
- **O9. No monotonicity for the body of a quantifier.** Dropping one conjunct under `\EE` costs EEElim + EEIntro and restating both formulas (lemma `Weaken`; `MachineClosedWF`/`SF`: 17 lines each). Under `\AA .. \EE` it is 4 rule steps. MISSING RULE (a derived rule `EEMono`: from `ASSUME NEW VARIABLE x PROVE F => G` infer `(\EE x : F) => (\EE x : G)`).
- **O10. One variable in the generic theorem.** Tuples must be packed and unpacked by hand (advice 8): 35 lines of wrapper and a 38-line lemma in `ProdConsFair`. MISSING THEORY (a library lemma for pairs), aggravated by O2/O3.
- **O11. Scope of the generic theorems.** `A => Next` is required for all states, not only reachable ones (the user must put typing into `GNext`/`GA`). One fair action (`FairMC`), or two (`FairMC2`, `FairSF2`). A countable conjunction needs one theorem with a quantified family and a fair scheduler; not attempted. MISSING THEORY.
- **O12. Subscripts.** `[][A]_Vars(t,c,b)` is a parse error ("Unexpected ("); a subscript must be an identifier or a tuple. PARSER, minor.

No obstacle came from the rules' stuttering conditions: every context of an EEElim or AAIntro step contained only specifications, `Cut`, `Clock`, history formulas and quantified formulas.

## 5. Suspected soundness problems

**One, with the default parser only.** `probes/lvl/HistGen2.tla` and `HistUse2.tla` [RUN]:

    ---- MODULE HistGen2 ----                    ---- MODULE HistUse2 ----
    EXTENDS TLAPS                                EXTENDS TLAPS
    CONSTANT F(_)                                VARIABLE v
    VARIABLE v                                   G(u) == IF u' = 0 THEN 1 ELSE 0
    THEOREM T == \EE h : h = 0 /\                I == INSTANCE HistGen2 WITH F <- G
       [][v' # v /\ h' = F(h)]_<<h, v>>          THEOREM Bad == [][FALSE]_v
    BY EEHistory                                 ... BY I!T; EEElim; PTL

`HistUse2`: "All 13 obligations proved." The theorem says that `v` never changes. Counter-model: `v = 0, 1, 1, 1, ...`.
Cause: `G` is an action-level operator substituted for a CONSTANT operator. EEHistory accepted `F(h)` because `F` is a declared CONSTANT operator; after the substitution the action is `h' = IF h' = 0 THEN 1 ELSE 0`, which no value of `h'` satisfies.
With `--parser sany` the module is rejected: "Level error in instantiating module 'HistGen2': The level of the expression or operator substituted for 'F' must be at most 0" and "A non-Leibniz operator substituted for 'F'".
The missing level check is older than the rules: `probes/lvl/CGen.tla` / `CUse.tla` prove `v' = v` from `THEOREM c' = c` and `INSTANCE CGen WITH c <- v`, with the baseline binary too. What is new is that the side conditions of the rules ("declared CONSTANT operator") inherit this hole. Either the rules should require the SANY parser, or instantiation should check levels.
My own instantiations substitute constant-level operators and pass SANY.

Nothing else. Checked and found correct [RUN]:
- All 10 negative attempts fail, under both parsers (section 6).
- `probes/Cheat.tla`: AAIntro with a fact that has an extra hypothesis on the eigenvariable is refused ("its hypothesis [](b = TRUE) is neither an antecedent of the body of the goal nor a usable fact ..."); EEElim likewise; a shadowed eigenvariable is kept distinct by PTL.
- `probes/Alpha.tla`: the backends do not instantiate `\AA` nor reason under `\EE`.
- A theorem of an instance cannot be used without a proof of the instantiated assumption.

## 6. Negative controls

Two kinds. (i) The tool **proves** that the pair is not machine closed: `NotMC1`–`NotMC5` (section 1). (ii) The natural proof attempt fails; `negative.sh` regenerates the attempts from the deliverables. All results [RUN], identical with both parsers.

| Control | Pair | Attempt | Fails at | Right place? |
|---|---|---|---|---|
| N1 | counter, `L == <>(x = -1)` | witness of `CounterMC` | 1/52: the final PTL step of `Core` (line 61), i.e. `L(h)` | yes: all safety steps hold, no fact can give `<>(h = -1)` |
| N2a | counter, `L == []<>(x = 0)` | witness counts | 1/52: final PTL step of `Core` | yes |
| N2b | same | witness jumps back to 0 | 3/52: `<1>4` `[h' = h+1]_h` (safety of the witness), `<1>6`, and the PTL step | yes: the return to 0 is not a step of S |
| N2c | same | witness stops | 2/52: `<1>6` (clock step is a counter step), PTL step | yes |
| N3a | counter, `L == WF_x(x > 99 /\ x' = x-1)` (SS 8.40) | witness performs the action | 3/52: `<1>4`, `<1>6`, PTL step | yes: the action is not a step of S |
| N3b | same | witness counts | 1/52: PTL step | yes |
| N3c | same | generic theorem, `A <- GDown` | 1/54: lemma `Sub`, `\A u, w : GDown(u,w) => GNext(u,w)` | yes, exactly: the first-order subaction condition |
| N4 | `x \in {1,2} /\ [][x' = x+x]_x`, `<>(x = 17)` | witness doubles | 1/52: PTL step | yes |
| N5 | dead end 2, `[]<><<Back>>_x` | witness alternates, stuck in 2 | 1/52: PTL step | yes |
| N6 | `ToggleSF` with `[](y = <<s,c>>)` instead of `[](b => ..)` (claims `S => S /\ L`) | proof of `ToggleSF` | 1/79: `FromGeneric <1>7`, `(b => g = x) /\ .. => (y1 = s /\ y2 = c)` | yes |

In N1, N2a, N3b, N4, N5 the six rule steps of the theorem are still accepted; they are conditional on `Core`, which is where the false claim lives.

Mutations of the positive proofs (`mutations.sh`, 10 mutations, all fail [RUN]) fail where expected: `FairMC` without `SubAction` (Core `<1>4`); `FairSF2` with a fixed-priority scheduler (Core `<1>11`, `<1>12`: "action 2 enabled and 1 was last => performed") or with a scheduler that forgets the last action (Core `<1>8`–`<1>10`); `FairSF2`, `ProdConsMC` without the clock (final PTL step of Core); `ProdConsMC` without `<>(b = FALSE)` (final PTL step of Core); `TwoCountersMC` with a scheduler that never performs `IncQ` (Core `<1>7`); `FairMC2` with a scheduler that never performs `A2`; `ProdConsMC` with a witness that never performs `Get`; `CounterFair` when the instantiated assumption is not cited.

A non-control worth recording: `WF(Steal)` for an action `Steal` that is not a subaction of the producer/consumer is nevertheless machine closed (Put and Get can alternate for ever, so Steal is never continuously enabled). "Not a subaction" does not imply "not machine closed"; I did not use it as a control.

## 7. (e) What the mailing-list discussion wanted

Helwer asked three things (Oct 2026).
1. *State "F is machine closed" in TLA.* Yes: `S(x) <=> CL(x)`, three lines of definitions. It is simpler than Merz's `CF` (one `\AA`, one `\EE`, no sequence-valued history) and does not have the two defects of `CF` described in T5 §3.2.
2. *Prove it with TLAPS.* Yes on this branch. Counter, `S => C(S /\ L)`: 25 lines of definitions, a 20-line lemma, a 23-line theorem; 52 obligations; 6 rule steps (EEClock, EEHistory, EEIntro, 2 EEElim, AAIntro); under 1.5 s. Both directions: 133 obligations (172 with the second liveness property `L2`). Two variables with fairness on one action: 131 lines, 66 obligations, 8 rule steps.
3. *Model-check it.* Not addressed; nothing here helps TLC.

Merz's remarks. He said the introduction rule is incomplete and must be supplemented by auxiliary-variable constructions. That is exactly what happens: every proof needs a history variable and an ever-ticking clock (his "infinite stuttering variable"); no prophecy variable was needed anywhere, including for strong fairness. He called his formulas unsatisfactory because they "mirror the semantic definitions". `CL` mirrors them too. What may answer that objection is `FairMC` / `FairSF2`: the classical *syntactic* criterion (fairness of subactions) is now a theorem of the logic, proved once, instead of a meta-theorem.

Would the participants accept it? My assessment:
- For: the statement is a TLA formula; proofs have no omitted step; the converse and the refutations show the formula discriminates; negative attempts fail at the semantically right obligation.
- Against: (i) the rules are trusted pragmas, checked by tlapm and by no proof kernel; (ii) the equivalence of `CL` with the semantic definition is a hand argument (section 2); (iii) a real specification must be restated with its variables as parameters (O3); (iv) with the default parser a level-incorrect INSTANCE breaks soundness (section 5); (v) the standard theorem for countably many fairness conditions is not covered.

## 8. What a user would need next

1. Fix INSTANCE with `ENABLED`: the abort (O2) and the opaque `EnabledWrapper` (O3). This is the single change that would let the closure be stated on existing specification modules.
2. Level-check instance substitutions with the default parser, or make the rules demand `--parser sany` (section 5).
3. `ExpandENABLED` for declared CONSTANT operators with primed arguments (O1).
4. AAIntro / EEElim facts with leading constant-level hypotheses (O5), already planned; and PTL instantiation of a lemma for a declared module-level variable.
5. A derived monotonicity rule for `\EE` and `\AA` (O9).
6. A library: `FairMC`, `FairSF2`, `CutPoint` as a shipped module `MachineClosure`, extended with an invariant parameter (`Inv(u) /\ A(u,w) => Next(u,w)`), an indexed family of fair actions, and a pairing lemma.
7. Normalise `#` in the PTL translation (O6), or at least say so in the failure message.
