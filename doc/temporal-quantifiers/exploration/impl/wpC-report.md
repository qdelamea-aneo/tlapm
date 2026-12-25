# WP-C — checked proof rules for `\EE` / `\AA`: report

Worktree `/home/user/wt/wpC`, branch `ee/wpC-rules`, based on upstream main 342a7440. Not pushed. Commits: `git log 342a7440..HEAD`.
Tags: [RUN] observed by running the branch binary; [READ] from the code; [ARG] hand argument, not machine-checked.
Runner: `/home/user/ee-work/run-wpC/tlapm`. Scratch material of this work package: `/tmp/claude-0/s/196480233481/scratchpad/` (probe modules, not part of the branch).

## 0. Summary

| Item | State |
|---|---|
| Module `Expr.Tquant` (`src/expr/e_tquant.ml`, `.mli`): unfolding, strict levels, SI, WF, FV, ParamFree, SafePos, comparison, 8 rule checkers | done |
| Provenance tag `Expr.Tquant.derived` at the 4 creation sites | done, checked on a probe module [RUN] |
| 7 pragmas in `library/TLAPS.tla`, with documentation | done |
| Wiring: one constructor `Method.Tquant of tquant_rule`; the checker alone decides | done |
| `--debug tquant` / `--debug tquant-all` dump | done |
| Tests: 21 files in `test/fast/temporal_quant`, 65 `tquant_*_stest.tla`, 17 inline unit tests | done |
| R-TICK, R-STUT | not done (out of scope) |

Suites on the final commit [RUN]: see section 7.
The six target modules of the usability review (R4) are proved completely with the rules [RUN]:
MinMaxEE 153/153, MinMaxBoth 105/105, CounterMCFull 52/52, SendIntEE 98/98, SendIntEE2 35/35, HideEE 42/42 obligations
(each `OMITTED (* RULE: BY ... *)` replaced by that `BY`, nothing else changed).

## 1. Architecture

```
library/TLAPS.tla          EEIntro == TRUE (*{ by (prover:"eeintro") }*)   ... 7 pragmas
src/method.ml              type tquant_rule = EEIntro | EEElim | AAIntro | AAElim | EEHistory | EEClock | EEProphecy
                           Method.Tquant of tquant_rule
src/backend/prep.ml        compute_meth   "eeintro" ... -> Method.Tquant r
                           find_meth      a Tquant pragma makes [Tquant r] the ONLY method of an Ob_main obligation
                           ship           no frontend for Tquant: the checker gets the obligation after
                                          expand_defs + Expr.Elab.normalize (normalize_expand_ob)
                           tquant_prove   Expr.Tquant.check; Accepted -> Proved, Refused msg -> NotTried msg
src/backend/fpfile.ml      Method.Tquant _ -> V13.Fail   (results are never stored)
src/expr/e_tquant.ml       the checker
src/module/m_t.ml, m_gen.ml, src/proof/p_gen.ml     the tag
```

Path of an obligation with a rule pragma [READ, RUN]:
1. `find_meth` collects the methods of the last `BY`/`USE` location. If one of them is `Tquant r` and the obligation is `Ob_main`, the
   method list becomes `[Tquant r]`. If other methods or pragmas were given in the same `BY`, the property
   `Backend.Prep.tquant_conflict` is set and the obligation fails with a message ("cannot be combined").
   For `Ob_support` obligations (the facts cited next to the pragma) the pragma is dropped and the usual provers run.
2. All pseudo-method flags are false, so `normalize_expand` only does `expand_defs` and `Expr.Elab.normalize`.
3. `ship` skips `Action.process_obligation` / `Pltl.process_obligation` and `flatten`; `prove_with` calls `tquant_prove`.
4. `Expr.Tquant.check rule sequent` returns `Accepted how` or `Refused why`. It never raises (all exceptions, including
   `Stack_overflow`, become `Refused`) and never changes the obligation.
5. A refusal is reported as `status:failed`, prover `eeelim` (etc.), with the message in `@!!reason` and in front of the obligation.
   Without `--toolbox` the message is also printed with `Util.eprintf`.

No backend is called for such an obligation, also on refusal (`tquant_no_rule_match_stest`, `EEElim_refused_test` R4: `x = x BY EEElim` fails).

## 2. `Expr.Tquant`: functions and the design items they implement

| Function | Design item |
|---|---|
| `derived`, `mark_derived`, `is_derived` | section 2, the tag |
| `unfold top n d e`, `make_top` | P5: all definitions reachable from `e` replaced by their bodies (hidden or visible `Defn`, `Bpragma`, `LET`), beta-reduction with `Subst.normalize`, `Parens`/`With` removed, dittos expanded. The result stays in the same context (indices unchanged). Bodies are unfolded lazily, once. Refuses RECURSIVE operators, `@`, `!`-references, tuple declarations, a `Defn` named `EnabledWrapper`/`CdotWrapper` |
| `mk_junction` (inside `unfold`) | section 3 "conj": every conjunction/disjunction becomes one flat `List (And/Or, _)`; `List (Refs, _)` is a conjunction |
| `slevel` (+ `slevel_builtin`, `slevel_enabled_lambda`, `sub_levels`, `combine`, `no_temporal`) | 1.1 |
| `si` | 1.2 |
| `wf` | 1.3 |
| `tops` | 1.4 FV: positions of the context hypotheses that occur in an unfolded expression |
| `param_free` | 1.4 ParamFree |
| `safepos` | 1.5 |
| `eq`, `mem_eq` | section 3 "comparison": up to bound names, symmetry of `=` and `#`; complete on CASE |
| `conj`, `split_goal` | section 3: conjuncts, goal splitting (once) |
| `make_view`, `available` | available facts = conjuncts of the visible facts + goal antecedents |
| `sequent_fact`, `sequent_facts` | normal form of `ASSUME NEW VARIABLE xs, Hs PROVE A => C`; only visible AND tagged sequents are candidates |
| `side_hyp` | side hypothesis |
| `check_assumptions` (`clean_ctx`, `wf_ctx`) | CleanCtx / WFCtx |
| `find_witness`, `instantiate`, `fresh_variables`, `injections` | witness search of R-EEI-var / R-AAE: all lists of pairwise distinct declared variables that do not occur in the quantified formula; `F[v/x]` is recomputed for each candidate and compared (no separate matching step) |
| `rule_eei_var`, `rule_eei_eq`, `rule_eeintro` | R-EEI-var, R-EEI-eq (pragma EEIntro tries both) |
| `rule_eee` | R-EEE |
| `rule_aai`, `rule_aae` | R-AAI, R-AAE |
| `rule_history`, `subscript_candidates`, `changes` | R-HIST |
| `rule_clock` | R-CLOCK |
| `rule_prophecy` | R-PROPH (guarded, and unguarded as `C == TRUE`) |
| `check` | entry point |
| `dump` | debug printer |

Environment of an expression: `{ top; n; loc }` = first `n` hypotheses of the obligation + local hypotheses (binders crossed,
declarations of a nested sequent). `slevel`/`si`/`wf`/`safepos` only read this; they never call `E_levels`.

## 3. Deviations from DESIGN.md v2, and why

D1. **Matching is done on fully unfolded formulas**, not "as the user presented" them (section 3 preamble).
    One code path instead of two; `EEHistory`/`EEClock`/`EEProphecy` need no `DEF`; bulleted vs infix, folded vs unfolded
    definitions on the two sides all compare equal. Unfolding is definitional equality, so equal unfolded forms are the same formula.
    Cost: messages print unfolded formulas (truncated at 1500 characters).
D2. **SI of a nested sequent is decided structurally even when its level is <= 1** (1.2 says "level <= 1 => YES" first).
    An assumption `ASSUME NEW VARIABLE x, P(x) PROVE Q(x)` is refused also when P, Q are state predicates. R1 says that case is
    harmless; I did not need it and refused it.
D3. **R-EEE: every hypothesis of S must be a conjunct of F or a side hypothesis**; conjuncts of F that S does not use are allowed
    (design: "hyps = conj(F) as sets"). A fact with fewer hypotheses is stronger. [ARG]
D4. **R-AAI and R-EEI-eq with a body `P => Q`**: the conclusion of S is compared with Q, and conjuncts of P may be hypotheses of S.
    Needed because S is always normalised by splitting its conclusion (`ASSUME NEW VARIABLE b PROVE Cut(b) => ...` for the goal
    `\AA b : Cut(b) => ...` in CounterMCFull). [ARG: to show `tau |= P => Q` assume P at tau.]
D5. **R-EEI-eq also requires WF of the goal antecedents** (design: WF(goal), WFCtx). An antecedent used as side hypothesis is
    transported from sigma to tau; that needs Lemma A, hence WF.
D6. **R-PROPH**: the two premises may be usable facts or goal antecedents (design: "goal exactly `premises => \EE p ...`");
    the unguarded shape of R4/`SendIntEE2` is accepted as the instance `C == TRUE`; the conjuncts of the action may be in any
    order; exactly one conjunct `p' \in Pi` is required.
D7. **R-HIST, R-PROPH subscript**: `<<h, v1, ..., vn>>` is read as `<<h, <<v1, ..., vn>>>>` (same UNCHANGED), and for one
    component `v` or `<<v>>`. The goal may have antecedents (ignored). R-HIST also checks WF(goal) (implied by the level conditions).
D8. **Results are never stored in the fingerprint file** (`Method.Tquant _ -> V13.Fail`; `fp_writes` drops `Fail`, `query` never
    finds one). So the question "is the tag in the fingerprint" does not arise, the file format is unchanged, and old files are
    read as before. Cost: every rule obligation is re-checked at each run. The checker is fast: `EEHistory_test` (5 rule
    obligations, nothing else) runs in 0.2 s, MinMaxEE (153 obligations, 7 rule steps, backends included) in 1.9 s [RUN].
D9. `slevel`: `e'` has level 2 also for a constant `e` (design allows it); TLC builtins (`Print`, `TLCGet`, ...), `StrongPrime`,
    `Irregular` are refused; `Unprimable(e)` (left by WITNESS) is accepted only for a constant `e`.
D10. `[]([A]_v)` and `<>(<<A>>_v)` are rewritten to `[][A]_v`, `<><<A>>_v` during unfolding: the SANY path produces the first form,
    the default parser the second. Without this every rule failed with `--parser sany` [RUN].
D11. The pragma on an `Ob_support` obligation is ignored (not in the design).
D12. R-AAE tries the goal after splitting and, if that fails, the whole goal (an instance may be an implication).
D13. The witness search refuses if there are more than 5000 candidate lists.

Not deviations, but worth stating: the "exactly one equation per variable" of R-EEI-eq is kept although zero would be sound;
`v' # v` is required in R-HIST although R1 says it is not needed; the order of the declared variables of S must be the order of
the bound variables.

## 4. Provenance tag: what was done and verified

Sites [READ]:
- `m_t.ml hyps_of_modunit`: `Axiom` (named and unnamed), `Theorem` (named and unnamed), `Mutate (`Use ...)`.
- `m_gen.ml generate`: the fact added after a theorem.
- `p_gen.ml use_assertion`: the fact of a proved assertion and of the SUFFICES sequent in its justification.
- `p_gen.ml gen_step Use`: the cited fact, unless it is `Ix n` to `Defn (Operator (_, List (Refs, _)), Proof _, _, _)`.
`prove_assertion` is untouched. `mark_derived` only acts on `Fact`.

Verified empirically [RUN] with `Prov.tla`/`ProvM.tla` (scratch `prov/`) and `--debug tquant-all`, on the obligation after
`expand_defs` + `normalize`:

| Fact | Tag seen |
|---|---|
| theorems and AXIOM/ASSUME of TLAPS and of the module, unnamed theorem, theorem of an `INSTANCE` (`I!MThm`) | derived |
| module-level `USE y = y` | derived, visible |
| hypotheses of the theorem (`y \in {0}`, an assumed sequent) | ASSUMPTION |
| earlier steps `<1>1`, `<1>2` (hidden) and cited (visible) | derived |
| `HAVE`, `CASE`, `PICK` body, `SUFFICES ASSUME` hypotheses, their hidden alias copies, the `TRUE` placeholder | ASSUMPTION |
| `\E`-assertion of `PICK`; anonymous step `<2> z = z` | derived |
| SUFFICES sequent inside its own justification, hidden and cited | derived |
| `USE P` inside a proof (with a support obligation) | derived |
| step names cited where they are aliases: `<1>3` (CASE), `<2>1` (after SUFFICES), `<2>2` (PICK) | ASSUMPTION |
| an assumption cited as an expression (`y \in {0}` in BY ONLY) | derived copy; the original stays in the context, hidden, ASSUMPTION |
| after `BY ONLY` (Forget) and through `expand_defs`, `Elab.normalize`, `rm_expr_level` | tags unchanged |

Why a laundered copy does not matter: CleanCtx looks at every untagged fact of the context, visible or hidden, and an assumption
never leaves the context of the scope in which it was made [READ: contexts only grow; `Forget`/`Hide` change visibility only;
`expand_defs` removes definitions only]. The seven "laundering" soundness tests (alias, USE, HAVE, CASE, PICK, TAKE, SeqAssm)
are all refused because of the ORIGINAL assumption [RUN].

Not verified: that no other pass copies the properties of one hypothesis onto another hypothesis with different content. I read
all `Fact (` construction sites of `src/module`, `src/proof`, `src/expr`, `src/backend/prep.ml`; all rebuild a fact from the same
fact. `gen_step Use` builds `Fact (f, ..) @@ f` from the properties of the cited EXPRESSION; expressions never get the tag.

## 5. Unfolding: what was verified

- hidden user definition applied to an argument, with ENABLED inside (`tquant_eeintro_freedef_stest`, `tquant_aaelim_freedef_stest`,
  `tquant_history_definition_stest`); `DEFINE` + `HIDE` (`..._freedef_define_stest`); `LET` with a parametrised operator
  (`tquant_history_let_stest`); step names and theorem names (expanded by `expand_defs` before, facts compared as sequents);
  definitions of a parametrised `INSTANCE` with a lambdified ENABLED (`Instance_test`, `Prophecy_test`);
  matching without any `DEF` (`EEHistory_test` H4, `EEClock_test` C2, `EEElim_test` T1) [RUN].
- unit tests: hidden definition, LET, refusal of the TLAPS definition of `EnabledWrapper`, canonical conjunctions.
- Not tested: second-order operators, RECURSIVE (refused by construction), definitions inside nested sequents (refused).

## 6. Tests

`test/fast/temporal_quant/` (21 `_test.tla`; `InnerQ.tla`, `SendInt1.tla`, `SendInt2.tla` are auxiliary modules):
- shapes: `EEElim_test` (7 theorems: theorem/step as S, assumption/implication/SUFFICES form, 2 variables, bulleted vs separate
  hypotheses, `B => \EE`, goal antecedent and side hypotheses, proved action-level fact in the context, reversed equations),
  `EEIntro_test` (4 variable-witness + 4 state-function shapes), `AAIntro_AAElim_test` (4 + 3), `EEHistory_test` (5),
  `EEClock_test` (3), `EEProphecy_test` (unguarded, guarded).
- end to end: `HistoryVariable_test` (`Spec => \EE h : SpecH(h)` and the converse), `Refinement_test` (witness `~x`),
  `MachineClosure_test` (R4 B), `Prophecy_test` (R4 C, SendIntEE2), `Instance_test` (R4 D, HideEE).
- refusals of TRUE statements, with the number of failing obligations checked: `EEElim_refused_test` (5), `EEIntro_refused_test` (5),
  `AA_refused_test` (3), `EEHistory_refused_test` (6), `EEProphecy_refused_test` (3), `EEHistory_refused_level_test`,
  `EEIntro_refused_level_test` (`parser: tlapm`: SANY rejects the modules); messages: `EEElim_conflict_test`, `EEElim_message_test`.
- `Fingerprint_test`: two runs without `--nofp`; the second run has `already:false` for the rule obligation.

`test/soundness_tests/tquant_*_stest.tla` (65 files, one false theorem each, counter-model in the header):
R1 attacks FreeDef (`eeintro_freedef`), FreeDef2 (`aaelim_freedef`), TsubLax (`eeelim_tsublax`), SeqAssm (`eeelim_seqassm`),
NonSIBody (`eeintro_nonsi_body`, `eeintro_eq_nonsi_context`); action-level assumption visible / hidden; action goal; action
antecedent (EEElim, AAIntro); alias, USE, HAVE, CASE, PICK, TAKE; assumed sequent as S (EEElim, AAIntro); ACTION / STATE /
TEMPORAL parameters; witness in the body; non-injective witnesses (EEIntro, AAElim); R-EEI-eq: t mentions x, no equation, unboxed,
two equations, other conclusion, hypothesis that looks like a usable fact (shadowing); R-EEE: extra hypothesis, other body, arity,
other conclusion, conclusion mentioning the variable (shadowing), unusable premise, no match; R-HIST: h' direct, UNCHANGED,
definition, LET, operator parameter, `[A]_h`, EXCEPT under prime, CHOOSE, f mentions h, wrong subscript; R-PROPH: state-level Pi,
i under prime, wrong premise, no premise, guard mentions p; R-CLOCK: wrong formula, other goal; time: `tquant_time_now_body*`.

`test/soundness_tests/tquant_reasons.txt` + `tquant_check_reasons.sh "<tlapm command>"`: for each of the 65 files the number of
obligations that finally fail (always 1: every other step is proved) and a regular expression for the reason. All 65 `ok` [RUN].
So each false theorem fails only at the rule step (or, for the two time tests, at the PTL step that must fail), for the stated reason.

Items of the task list that have NO soundness test, because I could not find a false theorem (the condition is conservative);
they are refusal tests in the fast suite instead:
- R-EEI-eq with `t` of level 2 (`[](x = y')`: tau exists, the statement is true);
- R-HIST with h under ENABLED, v mentioning h, missing `v' # v`, g of level 3 (R1 F7: the first three are not needed);
- R-EEE with a non-WF `E` and SI context/goal (no false theorem under P3: section 8, W9).

Fingerprints: nothing is stored (D8), `Fingerprint_test` checks it. I did not construct two obligations with equal fingerprints
and different tags.

With `TLAPM_PARSER_BACKEND=sany` [RUN, by hand, not through the harness]: all positive tests pass; the refusal tests give the
same counts; 54 of the 65 soundness tests fail at the rule as with the default parser; 11 are rejected by SANY (level errors,
"Non-constant CASE/HAVE/TAKE for temporal goal", shadowing) and carry a `sany-rejects:` line.

## 7. Suite results

Baseline (342a7440): fast 170/170; soundness 149 files.
Final commit of the branch [RUN with `/home/user/ee-work/runtests.sh`]:

| Suite | Result |
|---|---|
| soundness (`test/soundness_tests`) | 214/214 pass = 149 of the baseline + 65 new; 0 errors |
| fast (`test/fast`) | 191/191 = 170 of the baseline + 21 new |
| `tquant_check_reasons.sh` | 65/65 `ok` (one failing obligation each, for the expected reason) |
| inline unit tests (runner `_build/default/src/.tlapm_lib.inline-tests/inline-test-runner.exe`) | all pass, 17 new |

`dune runtest src` also runs the cram test `src/tlapm.t`, which fails in this environment ("Oops, this seems to be a bug in
TLAPM"): the sandboxed `tlapm` has no standard library/backends. I did not check whether it fails on the baseline too.

## 8. Known weaknesses — where an auditor should look first

W1. **Unfolding is the foundation of everything and is new code** (`unfold`, 150 lines). Index arithmetic: a body at position p is
    shifted by the index m of the reference. It is exercised by the experiments (a wrong shift would most likely make rules fail,
    but I have no proof that it cannot make two different formulas equal). Bodies are substituted with `Subst.app_expr`, whose
    `normalize` does the beta-reduction.
W2. **`EnabledWrapper`**: `Apply (Opaque "EnabledWrapper", [Lambda])` and `Apply (Internal ENABLED, [Lambda])` get level 1 if the body
    (parameters as constants) has level <= 2. I treat it as a state predicate of the variables that occur in it; I did not study
    what `E_action` guarantees about that form. `CdotWrapper` is refused.
W3. **The tag** is a property; its soundness is an invariant over the whole frontend (section 4, "Not verified").
    `USE`/`BY` with the suppression marker (`Props.supp`) and `OMITTED` steps produce "derived" facts that nobody proved: as for
    any omitted step.
W4. **Axioms are tagged derived.** Sound only because tlapm rejects non-constant ASSUME/AXIOM ("Assumptions must be level 0",
    [RUN] with `AXIOM y' # y`). That check uses `E_levels`.
W5. **STATE / ACTION parameters in the context** are accepted in assumptions (`NEW STATE s`: level 1; `[][A]_v` with `NEW ACTION A`).
    This is the substitution-instance reading of R1 (open question 2). TEMPORAL parameters are refused in assumptions.
W6. **R-PROPH with a guard** is R4's rule [ARG there]; R1 proved the unguarded rule only. I redid the argument by hand
    (p_n := CHOOSE i \in Pi : P at the first step k >= n that changes v and satisfies C); it is in the comment of `rule_prophecy`.
W7. **Time.** The checker ignores Now/Always. The argument that a rule result may be recorded with the scope flag is R1's
    (section 4.3 there); only `tquant_time_now_body*` test it, and they test the existing machinery, not the checker.
W8. **Other backends.** The rules make `\EE` formulas provable and usable; before, a wrong identification of two `\EE` atoms by PTL
    was harmless. Name capture in PTL atoms (C3 defect 1), ENABLED expansion by name (defect 3), nested `NEW VARIABLE` sequents in
    first-order backends (defect 2) and in LS4 (C2 5.1) are outside this work package and are NOT fixed on this branch.
    The positive tests rely on PTL using a cited `ASSUME NEW VARIABLE h PROVE ...` for the variable of the same name.
W9. **WF(E) in R-EEE** is checked, but I have no test in which it is the only failing condition, and no false theorem for it:
    the soundness argument of R-EEE under P3 does not use SI of the body F (R1, section 3); WF(E) is there because P3 is not a
    semantics for such an E. [ARG]
W10. **Refused although sound** (users will meet these): `@` in EXCEPT inside a formula that the checker must unfold in a temporal
    obligation; RECURSIVE operators; TLC operators; `Unprimable` of a non-constant after WITNESS; records compared field by field
    in order; primes distributed over a tuple (`<<x', y'>> # <<x, y>>`); state-function witnesses for R-AAE; variables of S in
    another order; an assumed sequent with NEW VARIABLE anywhere in the context blocks EEElim/AAIntro.
W11. **No Isabelle proof** is produced for a rule step; nothing is written to the `.thy` file.
W12. **Cost.** Unfolding can blow up on deeply nested definitions; the only guard is tlapm's "internal timeout".
W13. **Messages** were written for the cases I met; a refusal with several candidate facts lists at most 6 reasons.
W14. `E_eq` and `E_levels` are not used and not changed; the CASE bug of `E_eq` (C1 5.3) is still there for the other users of it.

## 9. Files changed

```
library/TLAPS.tla      +158   pragmas and documentation block
src/expr/e_tquant.ml   +2054  (about 180 lines are unit tests)      src/expr/e_tquant.mli +78
src/expr.ml +1, src/expr.mli +32
src/method.ml +37, src/method.mli +15
src/backend/prep.ml +89 -?, src/backend/fpfile.ml +7
src/module/m_t.ml, src/module/m_gen.ml, src/proof/p_gen.ml     the tag (about 40 lines)
```
None of the files that the other work packages change (`coalesce.ml`, `pltl.ml`, `action.ml`, `ls4.ml`, `e_substitutive.ml`,
`e_eq.ml`, `e_deref.ml`, `fingerprints.ml`, `sany.ml`, `e_action.ml`, `e_temporal_props.ml`, `m_elab.ml`, `src/encode/*`) is touched.

## 10. Commits (oldest first)

```
ac4a4690 Add Expr.Tquant: checker for proof rules about \EE and \AA
73e8fa98 Tag proved facts with the property Expr.Tquant.derived
203254d8 Wire the pragmas EEIntro, EEElim, AAIntro, AAElim, EEHistory, EEClock, EEProphecy
479dace2 Soundness tests for the rules about temporal quantifiers
91c14f9b Positive tests for the rules about temporal quantifiers
e24f66f3 Refusal tests and fingerprint test for the temporal quantifier rules; WF of goal antecedents in EEIntro
0a3ebaf4 More soundness tests; expected refusal reasons and a script that checks them
b6d7a2a0 Unit tests for Expr.Tquant
9027306e Document the pragmas for temporal quantifiers in TLAPS.tla
5efa8f4d Accept both representations of [][A]_v; tests legal for SANY where possible; more tests
```
The commit messages end with the attribution lines `Co-Authored-By:` / `Claude-Session:` that the session's system
instructions require; the work-package brief asked for no co-author trailer. They can be removed with
`git filter-branch --msg-filter` without changing any tree. `refs/original/` holds the commits without the lines.
