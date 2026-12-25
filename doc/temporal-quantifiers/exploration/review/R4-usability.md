# R4 — usability of DESIGN v1 on the target experiments

Tags: [RUN] executed on unmodified tlapm (342a744); [READ] from code or DESIGN; [ARG] hand argument, not machine-checked.
Modules: `/home/user/ee-work/review/R4-usability/`; runner `run.sh File.tla` (prefix `SANY=1` to lint too).
In the modules, every `\EE` rule application is `OMITTED (* RULE: BY ... *)`. No other step is omitted. SANY accepts all six main modules.

## 1. Verdict

The rule set is sufficient for the four targets, with one exception: R-PROPH does not give the paper's SpecP (F4). All non-`\EE` obligations are proved today [RUN].
But two things would break these proofs: B1 as written removes the only way to use a lemma about an eigenvariable (F1), and the rule
shapes force assumptions into a `Now` scope, where inline action reasoning is no longer usable by PTL (F2).

| Module | Theorem | Obligations proved | Rule steps omitted |
|---|---|---|---|
| `A/MinMaxEE` | A1 `Spec => \EE h : SpecH(h)`, A2 converse, A3 `SpecH(h) => I1(h)!Spec`, A4 `Spec => \EE y : I1(y)!Spec`, A5 `Spec => []Prop` via h | 129/129 | 7 |
| `A/MinMaxBoth` | paper's statement `(\EE mi,ma : I2(mi,ma)!Spec) => \EE y : I1(y)!Spec` | 92/92 | 4 |
| `B/CounterMCFull` | full machine closure theorem | 34/34 | 6 |
| `C/SendIntEE` | `Spec => \EE z : I2(z)!Spec` (prophecy) and the converse | 85/85 | 4 |
| `C/SendIntEE2` | same theorem, inline style, needs rule changes of F2 | 26/26 | 3 |
| `D/HideEE` | `LowSpec => \EE q : Inner(q)!Spec`, WF with a non-trivial ENABLED | 39/39 | 1 |

"Obligations" is tlapm's count and includes trivial ones. The omitted steps have only been matched against the rule text by eye.

## 2. Findings

### F1 BLOCKER — B1 removes lemma instantiation for flexible (and rigid) parameters
Every proof above cites lemmas `ASSUME NEW VARIABLE h PROVE F(h)` through PTL. This works only because PTL drops the binder and atoms are equal **by printed name**.
`probes/Names.tla` [RUN]: with `LEMMA M == ASSUME NEW VARIABLE h PROVE G(h) => [](h \in {0})`,
goal on `NEW VARIABLE h` is proved; goal on `NEW VARIABLE g`, or on a declared `x`, fails; SMT fails too. Rigid parameters behave the same (`RSame` / `RDiff`).
`probes/ren/CounterMCFull.tla` [RUN]: renaming the lemma's `h` to `h0` breaks the use of `Core` in experiment B.
B1 keys context variables on absolute position. The `h` bound in the cited sequent and the `h` of the goal then have different keys, so even the same-name case fails [ARG].
Consequence: A, B, C, D all stop working, and so may existing user proofs. (42 upstream example/test files contain both `ASSUME NEW` and `BY ... PTL`; how many depend on this was not measured.)
Fix, needed together with B1: before computing atoms, *instantiate* each visible fact sequent in negative position. For `Fresh`/`Flex` binder n, substitute the context
hypothesis of the same name and same kind (Flex->Flex, Constant->Constant; bounded domain becomes a premise). An instance of a universally valid fact is sound; names are only a heuristic for choosing it, no longer a proof of identity. Without a match, use an opaque atom.
Better in addition: a checked pragma that instantiates a cited sequent by matching. Names then need not agree, which matters because SANY forbids reuse of `h` when the goal is `\EE h : ...` (F7).

### F2 MAJOR — rule shapes force `Now` scopes; users need the implication form
R-EEE and R-EEI-eq want `ASSUME NEW VARIABLE x, F PROVE G`. F is normally `Init /\ [][Next]_v`, so it is `Now`, and every step proved in that scope is `Now` too.
PTL then cannot use an inline `Inv /\ [Next]_v => Inv'`.
`probes/Names.tla` [RUN]: `NowBad` (assumption form) fails; `NowOK` (`ASSUME NEW VARIABLE h PROVE F(h) => ...`, same steps) is proved.
`EqNow` is the DESIGN section 5 idiom `ASSUME NEW VARIABLE h, [](h = hbar) PROVE ...` inside a scope with a `Now` assumption: inline steps fail; `EqAnte`, its implication form, is proved.
So the section 5 comment "ordinary refinement proof" is false as soon as the low-level spec is assumed. The workaround is module-level lemmas over all variables, hence dependence on F1.
Fix: normalise S before matching. Flatten conjunctions; treat `ASSUME NEW VARIABLE x, As PROVE B => G` as `ASSUME NEW VARIABLE x, As, B PROVE G`; likewise split a goal `A => G` and add A to the visible facts. Then require each hypothesis of S to be
 (i) a conjunct of F (EEE), or `[](xi = ti)` (EEI-eq), or (ii) equal to an x-free visible fact or a goal antecedent. Same for AAIntro.
Soundness [ARG]: type (ii) hypotheses are x-free. For EEI-eq tau agrees with sigma off x, no condition. For EEE and AAI, an assumption or goal antecedent needs SI (add the goal antecedent to CleanCtx); a derived fact holds on tau because the scope's assumptions do.
Accepted shapes should include:
```
BY <1>2, EEElim    goal A => G        facts  A => \EE x : F ;  ASSUME NEW VARIABLE x PROVE A /\ F => G
BY <2>1, EEIntro   goal A => \EE x:F  fact   ASSUME NEW VARIABLE x PROVE A /\ [](x = t) => F
```
For the first shape, a fact `A => \EE x : F` with A visible after the split must count as E.
`C/SendIntEE2.tla` shows the result: one self-contained proof with inline steps and no lemma instantiation, all non-rule parts proved [RUN].

### F3 MAJOR — syntactic matching is too literal
`Expr.Eq` distinguishes a bulleted list `List(And, ..)` from infix `/\` (`src/expr/e_eq.ml`) [READ]. "Goal exactly `(h = f) /\ [][..]_..`" rejects the bulleted form that all my modules, and most users, write.
Similarly `(b => h = x)` split over several facts, `[](t = x)` instead of `[](x = t)`, `UNCHANGED`, `v'` versus `<<x', b', t'>>` when `v` is also unfolded.
Fix: one shared normal form for all rules: flatten/associate conjunctions, orient equalities, compare `v'` with `v` before any prime distribution. Let EEI-var take F from several visible facts, one per conjunct.
State which definitions are looked through. In A-D matching with folded definitions suffices, except that EEHistory/EEClock/EEProphecy need `DEF Rec`, `DEF Clock`, `DEF PR`.

### F4 MAJOR — R-PROPH does not give the paper's SpecP
It does fit SendInt: take P(i) == `Send => x' = i`, v == x, Pi == Int; the premise follows from Spec and the refinement to SendInt2 goes through (`C/SendIntEE`) [RUN].
But the conclusion lets `p' \in Pi` on *every* step. The paper has `RcvP == Rcv /\ p' = p`. `SpecPaper(p)` cannot be obtained from `PR(p)` by taking p itself as witness: on a Rcv step PR allows p to change.
It matters when a refinement mapping needs the prediction to survive intermediate steps.
Fix, one guard C (an action, i and p not free, level <= 2):
```
(Pi # {}) /\ [][C => \E i \in Pi : P]_v
   => \EE p : (p \in Pi) /\ [][v' # v /\ IF C THEN P[p/i] /\ p' \in Pi ELSE p' = p]_<<p, v>>
```
Soundness [ARG]: p_j := CHOOSE i \in Pi : P at the first step k >= j that changes v and satisfies C (any element of Pi if none). C == TRUE gives the current rule. The premise is the paper's condition (4.9).
`AddPaper` in `C/SendIntEE` derives the paper's SpecP from this formula [RUN]. The guard also has to be added to the side conditions: p not free in C.

### F5 MAJOR — theorems about declared VARIABLES cannot be reused for eigenvariables
Natural workflow: prove `Spec => \EE y : ...` in a module declaring `VARIABLES min, max`, then hide min, max. SANY forbids `\EE min` there, and transfer by INSTANCE fails:
- `J(mi,ma) == INSTANCE MinMaxEE WITH ...`: parametric theorems cannot be cited (`probes/ParUse.tla` [RUN]); on `A/MinMaxHidden.tla` tlapm also **aborts** (`hyps_of_modunit: naxs > #cx`, `m_t.ml:146`). I did not reduce this crash; the small attempt `probes/TopA.tla` does not reproduce it.
- `DEFINE K == INSTANCE M WITH u <- w` in a proof: accepted by SANY, tlapm aborts (`Module.Elab.anon#defns`; `probes/DefInst.tla` [RUN]).
- Through a module declaring `VARIABLES mi, ma` it works (`A/MinMaxHidden3.tla` [RUN]), but again gives a theorem about declared variables.
Workaround used in `A/MinMaxBoth`: parametrise every definition and lemma by the variables to be hidden, from the start.
Fix options: allow citing theorems of parametric instances (moves a trust boundary, see C6); or document the "parametrise everything" style as the supported one for v1.

### F6 MAJOR — #385 blocks the `Inner(q)!Spec` idiom when Inner has a named theorem or EXTENDS TLAPS before its definitions
[RUN] `D/Use*.tla`. Works: no theorem, unnamed theorem first, named theorem after the definitions. Broken: named theorem before (`UseNamed`), `EXTENDS TLAPS` (`UseTLAPS`): `I!Init(q)` becomes `out = 0 /\ I!Nat = 0`.
This is an unsound definition, not merely incompleteness. Real modules usually extend TLAPS. Fix #385 before the `\EE` rules and add these files as regressions; it is absent from DESIGN section 4.

### F7 MINOR — name clashes from SANY
SANY rejects `ASSUME NEW VARIABLE h, .. PROVE \EE h : F(h)` (`probes/Shadow.tla`: "Multiply-defined symbol"); tlapm alone accepts it [RUN].
So history/EEIntro steps need a second name (g in `A/MinMaxEE`, AddH), and lemmas must then use that name too, because of F1. Document it; use distinct names in the section 5 idioms.

### F8 MINOR — fairness under INSTANCE
In an instance, `WF_v(A)` is already expanded to `<>[]?EnabledWrapper(LAMBDA ..) => []<><<A>>_v`. PTL cannot relate it to `WF_v(Inner(q)!A)` written by the user, also with ExpandENABLED or Lambdify (`probes/WFInst.tla`, all fail) [RUN].
Working idiom: Inner defines `En == ENABLED <<Step>>_vars`; clients use `Inner(q)!En` with ExpandENABLED (`D/InnerQ.tla`, `D/HideEE.tla`) [RUN]. Expansion with the eigenvariable q works.
For the checker: SI must accept this Opaque application, although 1.1 lists Opaque as "NO". The level rule comes first, but a nullary Opaque gets level 0 (`e_levels.ml:429-432`) and would then be SI "yes" [READ].
Fix: test Opaque before level; whitelist only the ENABLED wrapper, with a unit test.

### F9 MINOR — R-HIST and the paper's per-subaction form
The single g suffices, as an IF over the subactions. With overlapping or quantified subactions, use CHOOSE: `probes/Hist.tla` derives `[NextH(h)]_<<v,h>>` for `(\E i \in S : A(i) /\ h' = h \cup {i}) \/ (B /\ h' = {})` [RUN].
Fairness: leaving L unchanged is free, since it stays in the context (paper 3.5). The variant `WF_<<v,h>>(A^h)` is provable by ordinary ENABLED reasoning (`Fair`, same file) [RUN]. No rule change; ship the derivation as an idiom, or a library example.

### F10 MINOR — PTL needs `(h = t)'`, not `h' = t'`
PTL links the prime of an atom only in the form `(q = qbar)'`. `HideEE` failed with `q' = qbar'` and passed after this change [RUN]. This is existing behaviour, but it occurs in every EEI-eq proof. The section 5 comment "using h = hbar, h' = hbar'" leads users into it.

## 3. Rule fit, step by step

| Rule | Used in | Fit |
|---|---|---|
| EEHistory | A1, Both, B | as-is modulo F3 (bulleted list, DEF). g mentions h unprimed and b', x' |
| EEClock | B | as-is modulo F3. A clock over {0,1}, as in the older CounterMC, does not match; restate it with FALSE/~ |
| EEElim | A1, A2, A4, A5, Both, B, C | as-is with assumption-form S whose body is one cited lemma; two variables at once in Both. Goal `A => G` first needs `ASSUME A PROVE G`, closed by `BY <1>1, PTL` |
| EEIntro (variable) | A1, A4, Both, B | as-is modulo F3 |
| EEIntro (`[](x = t)`) | C, D | as-is; t may mention an outer eigenvariable (C: `zbar(p)`) |
| AAIntro | B | as-is |
| EEProphecy | C | as-is for this refinement; not for the paper's SpecP (F4) |
| AAElim | none | not exercised |

SI/CleanCtx never got in the way: at each EEE/AAI step the untagged facts are specs, `Cut`, `Clock`, `Rec` or `\EE` formulas, all SI. The needed goals are SI too.
Wrapping steps such as `Spec => \EE ..` from `ASSUME Spec PROVE \EE ..` must be closed with PTL today; the default provers reject `\EE` (3 failures in MinMaxEE before I added PTL [RUN]). B2 would remove this.

## 4. Minimal changes, in order

1. B1 together with instantiation of cited sequents (F1).
2. Fix #385 (F6).
3. Hypothesis flattening and the `A => G` shapes in EEE, EEI-eq, AAI (F2), on top of a shared normal form (F3).
4. Guarded prophecy rule (F4), if prophecy is kept.
5. Documentation: naming, `(x = t)'`, `En` definition, parametrise-everything (F5, F7, F8, F10).

## 5. Not examined

The rules themselves (not implemented); soundness beyond the arguments marked [ARG]; `--parser sany`; AAElim; converse of machine closure (`C(S/\L) => S`);
stuttering variables; prophecy arrays; scaling to larger specs; whether existing upstream proofs depend on F1.
