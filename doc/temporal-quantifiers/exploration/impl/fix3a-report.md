# Fix 3a — time flags and constancy marks after INSTANCE, the domain of NEW c \in S, AAElim with an implication: report

Worktree `/home/user/wt/fix3a`, branch `ee/fix3a-time`, base 7251840d. Not pushed.
Tags: [RUN] observed; [READ] from the code; [ARG] hand argument.
Binaries (under `/home/user/ee-work/`): `run-int` = the tree before this work (7251840d); `run-fix3a` = HEAD (545089a1; the binary was built at cdbb293f, the last commit that changes a source file); `run-main` = upstream.
"Old" below means `run-int`, "new" means `run-fix3a`, default parser unless SANY is named. I did not run `run-main`: what upstream proves is taken from the red-team reports.

## 0. Result

| Item | Result |
|---|---|
| F1 (time of nested hypotheses after INSTANCE) | Closed at the substitution of INSTANCE. The 9 reproductions and 18 more variants, all proved by the old binary, are no longer proved [RUN]. |
| F2 (constancy mark of definitions made by INSTANCE in a proof) | Closed in `Module.Elab.anon#defns`. The 2 reproductions and 6 more variants, all proved by the old binary, are no longer proved [RUN]. |
| F3 (`NEW c \in S`) | Closed in `Pltl.expand_domains`; the magic number of fingerprint files changes, because the old result was reused [RUN]. |
| L1-C1 (AAElim with `B => \AA x : F`) | Implemented, with the argument in the comment of `rule_aae`. |
| L1-C4, L1-D1, L1-D2, L1-D3, mutation F1 (DOC) | Comment of `si` rewritten; `TLAPS.tla` corrected; each new sentence checked by a run. |
| L1-C2 | Not implemented, as asked; documented as a limitation with the way around. |

What remains open is in section 8.

## 1. F1 — time flags of nested hypotheses after INSTANCE

### Root cause, as verified

- [RUN] Old binary, default parser: `F1c`, `F1b`, `F1d`, `F1e`, `InstTime5`, `Par7`, `SanyClock`, `Clos3`, `ProvesFalse` (20/20, `THEOREM FALSE`) are completely proved. With `--parser sany`: `F1c`, `F1b`, `F1d`, `F1e`, `InstTime5`, `SanyClock` are completely proved; `Clos3`, `ProvesFalse`, `Par7` fail at the step that cites `Q(v)!L` (the SANY front-end loses the argument).
- [READ] The time of a `Fact` in a sequent is set once, by `E_anon.anon_sg#hyp`, and only for a fact whose time is `NotSet` (`E_temporal_props.compute_time`). `M_elab.localize` substitutes into the theorem with `Expr.Subst.app_expr`, and `E_subst.app_hyp` copies the time. `M_elab.normalize` then calls `anon#msequent`, which leaves a set time alone.
- [READ] `Pltl.box_assumptions` boxes every visible fact whose time is `Always`, at every depth of nested sequents.
- [RUN] In the failing obligation of `F1c`, the new binary prints the nested hypothesis as `ASSUME x = 1 (* non-[] *) PROVE FALSE (* non-[] *)`; the old binary prints the nested hypotheses of an instantiated theorem without that mark (seen on the first version of `att1/X01`, which it does not prove).

### What `Always` means, and why `Now` is the sound default [ARG, READ]

- `compute_time cx e` answers `Always` only if `e` is closed under suffixes in `cx`: if `e` holds of a behavior, it holds of every suffix. Then `e` and `[]e` are equivalent, and replacing one by the other changes no formula, at any polarity. This is the only justification for `Always` on a fact *inside* a sequent that is an expression.
- A fact at the top of the context of an obligation may also be `Always` because it is a theorem or a step proved in an "always" scope. Boxing it weakens the obligation's hypotheses only if it is not true always, which is what the scope time guarantees. These flags are not touched by this work.
- `Now` means "no box": PTL reads the sequent as it is written. The other backends never read the flag (see the consumers below), so they always use this reading. Hence a `Now` on any fact is the reading that all backends agree on, and it is sound wherever the literal sequent is a sound thing to have.
- For an imported theorem: in the instantiated module M the theorem was proved with the boxed reading, which is equivalent to the literal one *in M* (closure). So the literal sequent is valid in M, and its instance is valid by the instantiation rule of TLA+ (constant module: any expression for a constant; otherwise the level check of 0aa9ff10). The instance with all flags `Now` is that literal instance. Recomputing gives `Always` only where the instance is closed in the new context, which is again an equivalence.
- Polarity. Let the imported theorem be T = `ASSUME H1 PROVE D`, used as a hypothesis. A box on H1 (depth 1) weakens T: sound even when wrong. A box on a hypothesis H2 of H1 (depth 2) weakens H1 and strengthens T: unsound when H2 is not closed. Depth 3 is sound again, depth 4 unsound, and so on. The tests `instance_time_nested_hyp_depth3_stest` and `_depth4_stest` are two false theorems of this kind that the old binary proves [RUN].
- A wrong `Always` at depth 1 is not exploitable through another position either [ARG]: if T is valid, the boxed and the literal reading of T are both valid formulas, and any formula that contains T has the same value with either.

### Consumers of the flag (`grep Always|Now|NotSet|box_assumptions|compute_time|cited_time|check_time_change src/`) [READ]

| Consumer | Use | After this work |
|---|---|---|
| `Pltl.box_assumptions` | boxes `Fact (_, Visible, Always)` at any depth | unchanged; `NotSet` is not boxed |
| `E_temporal_props.check_time_change` | a `Now` fact or a bounded declaration makes the scope `Now` | `NotSet` now also makes it `Now` (it fell through to "keep Always" before) |
| `P_gen.cited_time` | time of a cited name: the flag of the fact in the context, else `compute_time` of the body in a `Now` scope | unchanged |
| `Fingerprints.fp_sequent` | prints the time of every visible fact, also in nested sequents (`fp_expr` calls `fp_sequent`); `NotSet` is `assert false` | unchanged |
| `P_simplify` (HAVE, CASE, PICK), `P_gen.prove_assertion` | compute or copy | unchanged |
| `Pltl.expand_domains` | time of `c \in S` | F3 |
| `E_tquant` | copies the flag when it unfolds; the rules read the sequent literally and use the property `derived`, not the time | unchanged |
| `E_fmt`, `Coalesce` (debug print) | print | unchanged |
| `sany.ml`, `xml.ml` | `Always` there is the SANY name of `[]`; facts are created `NotSet` | unchanged |
| `encode/*`, `type/*` | create facts `NotSet` after the fingerprint; not read by PTL | unchanged |
| Zenon, Isabelle, SMT, `Action` frontend | do not read the flag | — |

### What changed

- `src/expr/e_temporal_props.ml` (+ `.mli`, `src/expr.mli`): new `unset_time : expr -> expr`, which sets the time of every fact in an expression to `NotSet`, at every depth. The comment states the invariant and who must call the function.
- `src/module/m_elab.ml`, `localize`, case `Theorem`: `unset_time` on the theorem after the substitution of the instance. `normalize` then recomputes all times in the instantiating module (`anon#msequent` runs for every theorem unit, also those that come from an instance). No other function of `m_elab.ml` is touched for F1.
- `check_time_change`: `NotSet` counts as `Now`.

Why recompute and not reset to `Now`: with `Now`, a theorem with a nested ASSUME that is instantiated *with constants* loses the box that some proofs need; `instance_time_test` (first theorem, `C!MP`) is such a proof and passes [RUN].

### Sibling paths

| Path | Verdict | Evidence |
|---|---|---|
| Named INSTANCE, constant module, state function for a constant | affected and fixed | `instance_time_nested_hyp_stest` and 7 more [RUN old: proved; new: fail] |
| Unnamed INSTANCE | affected and fixed (same `localize`) | `_unnamed_stest`, `_submodule_stest` [RUN] |
| Parametrised instance `I(a) == INSTANCE` | affected and fixed. The theorem is `LAMBDA a : sequent`; the times are recomputed under the LAMBDA, whose parameters have kind `Unknown` (`E_visit.map`, case `Lambda`), so `Constness` does not take them for constants; a hypothesis that mentions a parameter is `Now` unless it is closed by its shape ([], ~<>, ...), and that survives any argument [READ, ARG]. Citing `I(x, y)!L` also creates an obligation that proves the instance again [RUN, `X24`]. | `_parametrised_stest`, `_state_parameter_stest`, `_variable_module_stest`, `tquant_instance_time_*` [RUN] |
| LET / DEFINE instance | not affected: `anon#defns` keeps only the definitions of the instance, its theorems cannot be cited (`Operator "I!L" not found`) | `att1/X26`, `X27` [RUN], [READ `make_defs`] |
| Two levels of INSTANCE | affected and fixed: the body of the middle module is substituted again and passes through `localize` again | `_two_levels_stest`, `_two_levels_own_stest`, `_instance_instance_stest` [RUN] |
| INSTANCE of a module that EXTENDS the constant module | affected and fixed | `_extends_instance_stest` [RUN] |
| EXTENDS of a module that instantiates | the old binary proves the false theorem, the new one does not. `M_flatten.exports` hands over the body *before* elaboration (`final_named`), so the INSTANCE is executed again in the extending module, through the fixed path [READ] | `_extends_stest` [RUN] |
| `Expr.Subst` applied to a `Fact` elsewhere | not affected. Non-shift substitutions outside INSTANCE (`grep scons src/`): beta-reduction in `E_subst.normalize` (reaches a sequent only through a parametrised theorem, see above), `Backend.Prep.expand_defs` and `E_elab.let_normalize` (substitute a definition body *for* a name; a constant-marked definition stays constant when expanded), `P_simplify` (TAKE / WITNESS, into a goal that is not a sequent), `M_elab` merging of identical definitions (a name for an equal definition), `E_tquant` (not an output) [READ] | — |
| Subexpression reference with arguments into a sequent (`E_deref`) | not affected: `T!(x)` and `T!(x)!2` on an ASSUME / PROVE give `Cannot instantiate non-binding expression`; `T!2` gives `subexpression of ASSUME/PROVE uses identifiers declared therein` | `att1/X19`, `X22`, `Xd` [RUN] |
| A cited sequent's NEW CONSTANT instantiated by a state expression | not affected in PTL: `Pltl.coalesce_fol` identifies a declaration of a cited sequent only with a declaration of the same kind (`same_kind`) [READ]; the other backends do not read the flag | `att1/X20`, `X21` (not proved, old and new) [RUN] |
| Assumptions of the instantiated module, added as hypotheses of the imported theorems (`localize_axioms`) | left as it is: these facts are created `Always` after `localize`. They are at depth 1 of the imported theorem, where a box only weakens it. For a constant module instantiated with a state function the flag is not justified by closure; see "depth 1" above for why this cannot be exploited, and section 8 | [READ, ARG] |
| Stored fingerprints | not affected: the time of every visible fact is in the fingerprint, so an obligation whose flag changed has another fingerprint | `fp/` (old then new without `--cleanfp`: F1c, InstTime5, SanyClock, ProvesFalse, DefInst1 are not reused, before the magic number changed), `fpp2/P1`–`P5` [RUN] |

## 2. F2 — constancy mark of definitions made by INSTANCE in a proof

- Root cause [READ, RUN]: `Expr.Constness.const_visitor` decides `Ix n` for a definition from the property `isconst` on the body of the definition in the context. `M_elab.normalize` recomputes it for every definition of a module-level INSTANCE (`const_visitor#defn`). `M_elab.anon#defns` (INSTANCE in DEFINE and in LET) did not, and the substitution keeps the properties of the root node. `DefInst1`, `DefInst2`: all 5 obligations proved by the old binary [RUN].
- Change: `anon#defns` runs `const_visitor#defn` on the definitions of the instance, in order, each in the context extended by the previous ones, before handing them to `super#defns`. Local to that method.
- Argument [ARG]: the mark is now computed from the substituted body in the context of the proof, by the visitor that computes it everywhere else. A definition of the proof context that has no mark counts as not constant (`is_const` defaults to false), which is the safe side.
- Other producers of definitions:

| Producer | Verdict | Evidence |
|---|---|---|
| INSTANCE in DEFINE | affected and fixed | `define_instance_constness_stest`, `_hide_`, `_case_`, `_have_`, `_suffices_` [RUN] |
| Parametrised instance in DEFINE (`I(1)!R` with `d <- y`) | affected and fixed | `_parametrised_stest` [RUN] |
| Two levels, implicit substitution, LOCAL definition behind an exported one | affected and fixed | `_two_levels_stest`, `_implicit_stest`, `att2/B03` [RUN] |
| INSTANCE in LET | not affected before either: `const_visitor` recomputes the marks of the definitions of a LET whenever it visits the expression; now also covered by `anon#defns` | `let_instance_constness_stest`, `att2/B07` (not proved by old or new) [RUN] |
| Module-level INSTANCE (named, LOCAL, unnamed, parametrised) | not affected (`normalize`) | `att2/B10`, `B11` [RUN] |
| Plain DEFINE, step names, theorem names | not affected: never marked [READ] | — |
| Levels of such definitions as the rule checker sees them | not affected: `E_tquant` unfolds and computes its own levels | `att2/B14`, `B16`: EEElim refuses the action `y' # y` hidden in `I!NE` [RUN] |
| SANY | INSTANCE in a DEFINE step stops tlapm with `Module "" unknown` (old and new) [RUN]. If that limitation is lifted the tests run and must fail: their trailer is `sany-rejects: Module "" unknown`. | — |

## 3. F3 — `NEW c \in S`

- Root cause [READ, RUN]: `Pltl.expand_domains` gave the hypothesis `c \in S` the time `compute_time cx S`. `Dom1`: 2/2 proved by the old binary.
- Change: `compute_time cx (c \in S)`. For a constant `c`, this is `Always` iff `S` is constant (the membership is then a constant formula); `\in` applied to anything else has no closure rule in `box_closure` [READ].
- Not changed for a level-correct module: the 13 `new_bound_time_*` tests of `fast/language` and the 9 existing `*new_bound*` soundness tests behave as before [RUN].
- Fingerprints [RUN]: this time is computed in the backend and is not in the fingerprint. With the fingerprints of the old binary and no `--cleanfp`, the new binary reported `Dom1` as proved (`already:true`). `Fpfile.magic_number` is now 20261225 and the file of the old binary is set aside (`.old`). **Possible merge conflict with fix3b if it changes the same number.**

## 4. Rule checker and documentation

### L1-C1 — AAElim with a usable fact `B => \AA x : F`

- Change: `rule_aae` (`src/expr/e_tquant.ml`) takes as candidates the available facts whose complete splitting (`split_goal`) is `B1, ..., Bn => \AA x : F` with every `Bi` available (`has_avail`: `TRUE`, or equal to a conjunct of a visible fact or to an antecedent of the reading of the goal). The witness search, `param_free` and `check_wf` then run on `\AA x : F` as before.
- Argument (in the comment of `rule_aae`) [ARG]: everything is about the current behavior s. The antecedents of the goal are assumed of s, the visible facts are true of s, so each `Bi` is true of s, so `\AA x : F` is. The rule needs nothing else: it puts no condition on the context (unlike EEElim and AAIntro, which carry facts to another behavior). Antecedents of the fact are never assumed; an `\AA` in antecedent position is not a candidate; implications are not chained.
- Tests: `fast/temporal_quant/AAElim_implication_test` (9 accepted uses, all refused before [RUN]); `AAElim_implication_refused_test` (4 true theorems that stay refused: antecedent hidden by `BY ONLY`, antecedent a step that is not cited, antecedent only the conclusion of another implication, one of two antecedents not stated; plus the way around); 6 false theorems `tquant_aaelim_implication_{missing,partial,curried,converse,nested,negation}_stest`, each refused with "there is no usable fact of the form"; one unit test (6 accepted, 8 refused shapes). `redteam2/relaxations-pace/K4.tla`: 2/28 failed before, 1/28 now (B1, which is L1-C2) [RUN].

### L1-C4 — comment of `si`

No change of behavior. The comment now lists the four clauses and says when the clause for ASSUME / PROVE is not reached (a sequent inside a formula of level at most 1 that is not itself a sequent), with the argument why that is sound.

### Documentation (`library/TLAPS.tla`)

| Item | New text says | Checked |
|---|---|---|
| L1-D1 | the bound variable may be at any position of the subscript tuple (EEHistory, EEPace, EEProphecy); with one other component w, v may be `<<w>>`; the subscript of the fairness conjunct of EEPace is t | `dup/H5`, `H6`, `H8` proved, `H7` refused, both parsers [RUN] |
| L1-D2 | in the first form of EEIntro an implication that is an antecedent of the goal fires too | `dup/H4`, both parsers [RUN] |
| L1-D3 / L1-C1 | AAElim reads `B => \AA x : F`; no chaining | tests above |
| L1-C4 | where an ASSUME / PROVE that declares a variable is refused, and the exception for a state predicate that contains its name | [READ]; the accepted case is the red team's `D2.tla` N1 |
| mutation F1 | SANY rejects a bound variable whose name is declared, a NEW with the name of a module variable or constant, and a NEW of another kind; it accepts a second `NEW VARIABLE h` in the same ASSUME, in a nested ASSUME and in a step; the second hides the first | `dup/E1`–`E9`, `G1`–`G5`, `H1`–`H3` with `--parser sany` [RUN] |
| L1-C2 | limitation: EEElim, AAIntro, AAElim do not chain implications; the way around (put the formula among the antecedents, conclude with PTL) | the way around is `K4.tla` B2 [RUN] and `W3` of the refused test |

The SANY observation is wider than the red team's sentence: a NEW VARIABLE of the same name is also accepted in a nested step (`E1`, `E2`, `E5`), not only twice in one ASSUME.

## 5. Tests added

Soundness (43 files; "old" = proved completely by the old binary, default parser):

- F1, 27 files: `instance_time_nested_hyp_{,box_,unnamed_,definition_,two_params_,parametrised_,clock_}stest` and `tquant_instance_time_{proves_false,aaintro}_stest` (the reproductions; all old), then `_depth3`, `_depth4`, `_two_hyps`, `_mixed`, `_new_constant`, `_two_levels`, `_two_levels_own`, `_extends_instance`, `_extends`, `_instance_instance`, `_use`, `_formula`, `_case`, `_have`, `_action`, `_submodule`, `_state_parameter`, `_variable_module` (all old).
- F2, 9 files: `define_instance_constness_{,hide_,parametrised_,case_,have_,suffices_,two_levels_,implicit_}stest` (8, all old) and `let_instance_constness_stest` (not old; it documents the LET path).
- F3, 1 file: `new_bound_temporal_domain_time_stest` (old).
- AAElim, 6 files (not old: they guard the new relaxation).
- Auxiliary modules: `InstTimeB`, `InstTimeC`, `InstTimeD`, `InstTimeMid`, `InstTimeMid2`, `InstTimeExt`, `InstTimeVarMid`, `InstTimeVar`.
- With SANY: see section 7.

Fast (6 files): `regression/instance_time_test`, `instance_time_parametrised_test`, `instance_time_two_levels_test`, `define_instance_constness_test`; `temporal_quant/AAElim_implication_test`, `AAElim_implication_refused_test`.
`instance_time_test`, `_parametrised_test` and `_two_levels_test` each have one obligation that the old binary does not prove (`[](x \in Nat => x + 0 = x)` from the imported `ASSUME a \in Nat PROVE a + 0 = a`): the old flag made the hypothesis `[](x \in Nat)` [RUN]. So the fix also makes imported theorems usable state by state.

## 6. Attacks on the fix (scratch: `/tmp/claude-0/s/196480233481/scratchpad/fix3a/`)

Runner `att1/run.sh`, `att2/run.sh`: old binary, new binary, new binary with SANY, always `--cleanfp`. No attack succeeds on the new binary.

- F1, `att1/`, 31 modules: X01–X18 and X16b (depth 3 and 4, two hypotheses, mixed, bounded declaration, NEW constant, two levels, EXTENDS in both orders, LOCAL + USE, name as formula, SUFFICES / CASE / HAVE, restated lemma, action and temporal formula for the constant, submodule, STATE parameter), X19–X27 (subexpression references, NEW CONSTANT of a cited sequent, parametrised instance of a module with a variable, DEFINE / LET instance theorems), Y1–Y3 (module-level USE, a "now" scope with PICK, the imported theorem as a hypothesis of a lemma). Proved by the old binary: 18 (X01–X04, X06–X13, X15, X16b, X17, X18, X25, Y1); 18 variants became tests (section 5). Not proved by either binary: X05, X14, X20, X21, X24, Y2, Y3. Rejected with an error by both: X16 (a parse error of mine), X19, X22, X23, X26, X27.
- F2, `att2/`: A1–A7, B02, B03, B05, B06, B07, B09, B10, B11, B14, B15, B16. Proved by the old binary: A2, A4, A5, A7, B02, B03, B09 (and A1, which is valid). None by the new one except A1.
- AAElim, `att1/Y4`: six shapes around `B => \AA h : F` (the antecedent B is nowhere stated; `~B => ...` with `~~B`; a disjunction; the implication as the antecedent of another one; a boxed implication; `\AA h : (B => F)`): five are refused, the sixth is a plain instance and is accepted [RUN].
- Rules reading an imported lemma: `tquant_instance_time_proves_false_stest` (EEClock + EEElim around a PTL step that cites `Q(h)!L`), `tquant_instance_time_aaintro_stest` (AAIntro); `att2/B14`, `B16` (EEElim with an action hidden in an instance definition). Valid uses: `fast/temporal_quant/Instance_test`, `LeadingFact_test`, `NestedInstance_test` pass with both parsers (section 7).
- Fingerprints, `fpp2/pair.sh`: version a (constants; valid) is run first, version b (the same text with VARIABLES; false) second without `--cleanfp`. P1–P3 (F1 shapes), P4, P5 (F2), P6 (`NEW c \in {x}`): b fails with a's fingerprints exactly as in a clean run, with a's fingerprints written by the new or by the old binary [RUN]. P2's version a is not proved, so P2 shows nothing.

## 7. Suites [RUN]

"Before": the tree 7251840d (extracted with `git archive` into the scratch directory `base/`) with the binary `run-int`. "After": HEAD with `run-fix3a`. Same harness (`test/TOOLS/do_tests`, `do_soundness_tests`), default parser unless stated.

| Check | Before | After |
|---|---|---|
| fast | 242/242 | 248/248 (242 + 6 new) |
| soundness | 366/366 pass (365 fail an obligation, 1 `known:`) | 409/409 pass (408 + the same 1 `known:`); every exit code 0 |
| `tquant_check_reasons.sh` | 128 `ok`, nothing else | 136 `ok`, nothing else (128 + 8 new) |
| inline unit tests | `e_tquant.ml` 32 (fix2 report, not re-run) | `e_tquant.ml` 33, `e_temporal_props.ml` 13, exit code 0 |
| `fast/temporal_quant`, `TLAPM_PARSER_BACKEND=sany` | 38/38 (fix2 report, not re-run) | 40/40 |
| `fast/temporal_quant`, default parser | — | 40/40 |
| `fast/regression`, `TLAPM_PARSER_BACKEND=sany` | not run | 106/106 (the two tests marked `parser: tlapm` are skipped) |
| the 43 new soundness tests with `TLAPM_PARSER_BACKEND=sany` | — | 43/43 pass: 30 fail an obligation, 13 are rejected with the message of their `sany-rejects:` line (table below) |
| experiment proofs (`expcheck-fix3a/fix3a.out`) | `expcheck/int.out` | identical file (`diff` is empty): 28 positive modules completely proved with both parsers; the 6 `Neg*` modules fail with the same counts with both parsers; the 15 modules without theorems print nothing, as before |

Existing tests whose outcome changed: none.

The 43 new soundness tests, one by one (`st.sh`, scratch files `new43-*.out`):

| Binary, parser | Completely proved (the hole) | Fail an obligation | Rejected as the trailer says |
|---|---|---|---|
| old, default | 36 | 7 (`let_instance_constness_stest` and the 6 AAElim tests, as intended) | — |
| old, SANY | 19 | 11 (the same 7, and 4 that cite `Q(v)!L`, whose argument the SANY front-end loses) | 13 |
| new, default | 0 | 43 | — |
| new, SANY | 0 | 30 | 13 |

Of the 13 rejections, 6 are the INSTANCE in a DEFINE step (`Module "" unknown`, an error of tlapm, not of SANY), and 7 are errors of SANY (CASE for a temporal goal, 2 files; HAVE for a temporal goal, 2 files; `[]` of an action; the level of the argument of `I!RigidN`; a temporal formula used as a set).

The first run of the reasons check at cdbb293f printed one `FAIL`: my own new test `tquant_aaelim_implication_curried_stest` had a second failing obligation in the proof of its (valid) lemma. The test was repaired in 545089a1 (its lemma is now completely proved, 1/13 fails) and the check was run again on all 136 files. The suites `fast` and `soundness` ran at cdbb293f; 545089a1 changes that one test file only, and the test was re-run alone.

Full runs were also made earlier: `fast` at 2025d41f (247/247) and `soundness` at 6a773c5d (409/409).

Upstream examples, old and new binary, `--cleanfp --toolbox 0 0`, in two separate copies of `examples/`:

| Module | Old (proved/total) | New (proved/total) |
|---|---|---|
| Dekker/Dekker | 504/504 | 504/504 |
| EWD840 | 209/209 | 209/209 |
| TPCommit/TwoPhase | 13/13 | 13/13 |
| TPCommit/PTwoPhase | 20/20 | 20/20 |
| TPCommit/PTCommit | 6/6 | 6/6 |
| two_phase/TwoPhase | 15/15 | 15/15 |
| Channel/BoundedBuffer | 204/204 | 204/204 |
| paxos/Paxos | 304/304 | 304/304 |
| SimpleEventuallyInt | 52/52 | 52/52 |
| CountDown | 31/31 | 31/31 |
| ByzPaxos/Consensus (with `-I test/fast/regression/consensus` for the module Functions) | 49/49 | 49/49 |
| ByzPaxos/VoteProof (same `-I`) | 780/788 | 780/788 |

VoteProof: 8 obligations fail with both binaries (the red-team report has 779 and 780 of 788 for upstream and the branch, as time-outs); I compared the counts, not the identity of the 8.

Commands: build `/home/user/ee-work/mkrun.sh /home/user/wt/fix3a /home/user/ee-work/run-fix3a`; suites `/home/user/ee-work/runtests.sh /home/user/wt/fix3a /home/user/ee-work/run-fix3a fast|soundness|fast/temporal_quant <log>` (with `TLAPM_PARSER_BACKEND=sany` exported for SANY); reasons `cd test/soundness_tests && ./tquant_check_reasons.sh "/home/user/ee-work/run-fix3a/tlapm --cleanfp"`; unit tests `dune build src/.tlapm_lib.inline-tests/inline-test-runner.exe`, then in `_build/default/src`: `./.tlapm_lib.inline-tests/inline-test-runner.exe inline-test-runner tlapm_lib -source-tree-root .. -only-test expr/e_tquant.ml`.
Scratch: `/tmp/claude-0/s/196480233481/scratchpad/fix3a/` (`final.sh`, `final.out`, `fast2.log`, `snd2.log`, `reasons3.out`, `tq2.log`, `tq2s.log`, `reg2s.log`, `basesuite.sh`, `base.out`, `ex-old.out`, `ex-new.out`, `att1/`, `att2/`, `fpp2/`, `fp/`, `dup/`, `pos/`, `repro/`).

## 8. Open points, and what I did not verify

Not fixed, or new limitations:

1. **Completeness loss for parametrised instances with constant arguments.** The times of a theorem of `P(u, w) == INSTANCE ...` are computed once, under the parameters, so a hypothesis that mentions a parameter is `Now` even when the instance is later used for constants. `ASSUME ASSUME k = 1 PROVE j = 1 PROVE [](k = 1 => j = 1) BY P(k, j)!MP, PTL` is proved by the old binary and not by the new one (`pos/ParConst.tla`) [RUN]. Way around: a separate instance without parameters (`C == INSTANCE ... WITH a <- k, b <- j`, first theorem of `instance_time_test`). Only a hypothesis of a hypothesis is concerned; a hypothesis at the top of the imported theorem that is `Now` makes the fact stronger, not weaker.
2. **The assumptions of an instantiated module** (`localize_axioms`) are still added to the imported theorems with the time `Always`, without a closure test. I left this alone: it is the weaker reading at the only position where these facts occur, existing tests depend on it, and I have an argument, not a proof, that it cannot be exploited from another position (section 1). The cleaner state would be `NotSet` there too; it would make imported theorems of a constant module with an ASSUME usable state by state.
3. **No guard in PTL.** `Pltl.box_assumptions` still trusts the stored flag of a nested hypothesis. A second line of defence (box a nested hypothesis only where the box weakens the obligation's hypotheses, or where `compute_time` confirms closure at that point) is possible; I did not add it, because the decision would then depend on something that is not in the fingerprint, and because it needs polarity tracking that must itself be right. The soundness of the flags rests on the invariant "a nested fact is `Always` only if it is closed under suffixes in its context", which holds for every producer I found (section 1), not on a check at the point of use.
4. **Fingerprint magic number** changed to 20261225 (section 3): a one-line conflict with fix3b is possible if it changes `Fpfile.magic_number` too.
5. L1-C2 is not implemented (as asked); `TLAPS.tla` documents it.

Not verified:

- THF / Zipperposition, SPASS, E, cvc5, veriT, Yices are not installed; only LS4, Zenon, Isabelle and Z3 ran.
- With SANY, `tquant_instance_time_proves_false_stest`, `tquant_instance_time_aaintro_stest`, `instance_time_nested_hyp_parametrised_stest` and `_state_parameter_stest` fail for a reason that is not the fix: the SANY front-end loses the argument of `Q(h)!L` (the old binary fails them too). A SANY module that reaches a `NEW VARIABLE` through a parametrised instance could not be written, so `THEOREM FALSE` with SANY was not reproduced before the fix and is not tested after it. The route without parameters (`instance_time_nested_hyp_clock_stest`, a false statement about a module variable) is proved by the old binary with SANY and not by the new one.
- I did not re-audit `box_closure` case by case, nor `Expr.Constness.const_visitor` (it takes every `Opaque` name for a constant, and ignores the arguments of a subexpression selector `Bang`; I found no input that reaches either after elaboration).
- The soundness suite was not run as a whole with SANY; only the 43 new files, `fast/temporal_quant` and `fast/regression`.
- `-C`, `--safefp`, the LSP server, Toolbox line ranges.

Seen and not investigated:

- `M_t.hyps_of_modunit` drops the first `naxs` hypotheses (the instantiated assumptions) of an imported theorem when it builds the context used during elaboration, while `M_gen.generate` uses the whole sequent for the obligations. The two contexts give the same theorem name two different statements.
- `M_elab.normalize`: a named theorem whose name is already in the context (`redundant`) is renamed and given the proof `OBVIOUS`.
- An INSTANCE in a DEFINE step or in a LET does not load the module (`Module "..." unknown` unless the module is instantiated or extended at module level too); with SANY an INSTANCE in a DEFINE step stops tlapm with `Module "" unknown`.
- Citing a theorem of a parametrised instance (`BY I(x, y)!L`) makes an obligation that proves the instance again; the imported theorem itself is "forcibly hidden". So such a citation works only when the default backends can prove the statement again.
- SANY accepts `I(y)!RigidN` only for a constant `y` when the parameter replaces a constant of a module with variables (`Level error in applying operator`); the default parser accepts it and relies on the re-proof at citation (`att1/X24`: the false `y = 0 => [](y = 0)` is not proved).
- `Fingerprints.time_to_string` is `assert false` on `NotSet`: a fact whose time is never computed would crash tlapm there. None occurred in any run.
- SANY accepts a second `NEW VARIABLE d` of the same name also in a nested step, which the red-team report did not say (section 4).

## 9. Commits

```
b8d43c2f Tests for the time of facts and the constancy of definitions after INSTANCE
efa89f4a INSTANCE: compute the time of the facts of imported theorems again
ea7f6481 More tests for the constancy of definitions made by INSTANCE in a proof
82a6bf20 Compute the constancy of definitions made by INSTANCE in a proof
066f59aa PTL: the time of NEW c \in S is that of the formula c \in S
09021f56 More soundness tests for the time of imported facts
a869e880 Tests for AAElim with a usable fact B => \AA x : F
7a081f41 AAElim: read a usable fact B => \AA x : F
2025d41f TLAPS.tla: make the documentation of the rules match the checker
6a773c5d Regression test: imported theorems through two levels of INSTANCE
cdbb293f Comment of si: list the declarations that an ASSUME / PROVE may not have
545089a1 Soundness test of AAElim with two antecedents: complete the proof of its lemma
```
