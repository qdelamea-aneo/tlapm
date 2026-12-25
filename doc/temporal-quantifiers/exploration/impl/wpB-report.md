# WP-B — small front-end fixes: report

Worktree `/home/user/wt/wpB`, branch `ee/wpB-frontend-fixes`, based on upstream main 342a7440. Not pushed.
"Base" below is a binary built from 342a7440; "new" is the branch head. [RUN] = observed; [ARG] = argued, not machine-checked.

## 0. Summary

| Item | Result | False theorem proved by base? [RUN] |
|---|---|---|
| B1 substitutivity under `\EE`/`\AA` | fixed | yes (3 tests) |
| B2 CASE arms, binder names (`E_eq`, LevelComparison) | fixed; plus bound-name capture in LevelComparison | yes (4 tests) |
| B3 label under `\EE` | fixed | yes (1 test) |
| B4 fingerprints | fixed; audit found 6 more collisions, all fixed | yes (7 tests) |
| B5 `NEW VARIABLE` with SANY | **already fixed in the base** (b6f1f03a, 9 Dec 2026): tests only | no |
| B6 ENABLED / `\cdot` by variable name | fixed | yes (2 tests) |
| B7 time of `\EE`/`\AA` | implemented for all four combinations | n/a (completeness; 4 guard tests) |
| B8 issue #385 | fixed | yes (2 tests) |
| B9 level assertion failures | regular error messages | n/a |

## 1. Changes and soundness arguments

### B1 `src/expr/e_substitutive.ml`, `compute_substitutivity_array#expr`
Case `Tquant`: `scope` becomes `false`, so a parameter occurring under `\EE`/`\AA` is not substitutive.
* Argument [ARG]: "substitutive" lets a backend conclude Q(s) = Q(t) from s = t in the current step. `\EE x : F` holds for s iff F
  holds for some t equal to s up to stuttering and x. If the argument is of action level, its value in the first step of t differs from
  that in s, so s = t does not transfer. (y = 1,0,0,...: `y' = 0`, Q(y') true, Q(0) false.)
* State-level arguments: excluding them is **not needed** for soundness when the parameter occurs under no other modal operator: the
  first states of s and t agree on everything but x, and substitution avoids capture. They are excluded anyway, because the information is
  one Boolean per parameter, computed without knowing the arguments. Constant-level arguments stay substitutable (the coalescer
  tests the level first).
* Lost: `ASSUME y = 0, Q(y) PROVE Q(0)` with Q hidden and `\EE` over a state-level body. Workaround: expand Q.
* The same method now computes the information of a not yet expanded LET operator on demand; needed by B4 only.

### B2 `src/expr/e_eq.ml`, `src/expr/e_level_comparison.ml`
* CASE: `arms` is recursive, so all arms and OTHER are compared (OTHER already was).
* `Tquant` binders are compared by number in both files. Indices are de Bruijn, so this is alpha-equivalence in `E_eq`.
* LevelComparison compares *names*, so comparing lengths alone would have been **unsound**: `\EE x : x = 1` (valid) would match
  `\EE z : x = 1` with x free. So identifiers bound inside the compared expressions are now compared by position (`Ix m`, `Ix n` with m or n
  bound locally: m = n). The two contexts grow in lockstep, so equal indices mean corresponding binders.
* This also closes C1 5.4, not in the task list: base proves `\E x : x # x`, hence FALSE, from
  `ASSUME NEW CONSTANT c PROVE \E x : x # c` BY LevelComparison.

### B3 `src/expr/e_deref.ml`, `deref_label.reify_cx`
A `Flex` binder gets a placeholder `\A`, like `Fresh`, instead of being dropped with `shift (-1)`. The placeholder is always instantiated
with the label's argument, so it never survives as a rigid quantifier. That needs the label to list the variable (a rule of TLA+ that the
TLAPM parser does not check): otherwise tlapm now reports an error and stops.

### B4 `src/backend/fingerprints.ml` (and `e_substitutive.ml`)
Pairs with the same fingerprint in base; in each, the valid one makes tlapm accept the false one [RUN]:
1. binder without domain: `\A u : \E v : v = 0` / `u = 0` (the reported one). Every bound identifier now prints its number, also for
   shared domains (`x, y \in S`). Numbers and domains of `\A`/`\E` are now paired in order; they were reversed, which was harmless.
2. LET: `LET a == 1 b == 2 IN a` / `IN b`.
3. kind of a bounded declaration: `NEW CONSTANT s \in S` / `NEW STATE s \in S`, goal `s' = s`.
4. nested declaration vs context: `ASSUME NEW VARIABLE v PROVE v = 0` / `PROVE w = 0`.
5. nested sequents restarted the numbering, so different context identifiers got the same number.
6. hidden definitions printed only their level. `G(a) == a = y` and `F(a) == ENABLED (a' = 1)` agree on it, but only G is
   substitutive: `x = 0, G(x) |- G(0)` is valid, `x = 0, F(x) |- F(0)` is false. Level weights and the substitutivity array are now included.
7. pragmas with a definition other than TRUE lost their arguments: `F(0)` / `F(1)`.
* Audited without finding a collision: Tquant, Lambda, CHOOSE, SetSt, SetOf, Fcn (they print numbers; SetOf/Fcn share fix 1 for shared domains).
* Argument [ARG]: each identifier has a number unique in the obligation; each binder and each used declaration prints it; so the string
  determines the obligation up to alpha-renaming, unused declarations and hidden bodies.
* Old fingerprint files: the magic number is unchanged. The strings change wherever the old ones were ambiguous, so wrong old
  results are not found again. Consequence: most stored results are recomputed once.

### B5 `src/sany/sany.ml`: no change
`convert_assume_prove` already returns `Flex` for `NewVariable`; the `NewVariable -> State` line is now unreachable. Base passes the new
tests with both parsers.

### B6 `src/expr/e_action.ml`: `flex_to_fresh_opaque`, `normalize_lambda_signature`
The table of fresh constants records the absolute position of the declaration. A second variable with the same name gets another
constant (`x#1#<position>`), and final names are distinct within one signature. When there is no clash, names and order are as before.
* Argument [ARG]: the context only grows at its end during the traversal, so the position identifies the declaration.
* Audit: `collect_vars` / `collect_primed_vars` (here and in `E_visit`) still merge by name. They are used only to test that sets
  of primed variables are disjoint; merging can only add an intersection, so a rule is refused, never wrongly applied. Unchanged.

### B7 `src/expr/e_temporal_props.ml`, `visitor#expr`
`Tquant` visits its body with the same polarity. Let s ~ t mean equal up to stuttering and the values of x.
(1) if s ~ t, every suffix s' of s has a suffix t' of t with s' ~ t'; (2) if t' ~ s' with s' a suffix of s, prepending the skipped states
of s to t' gives u ~ s with suffix t'. Suppose F is closed under suffixes:

| polarity | formula | why closed |
|---|---|---|
| box | `\EE x : F` | witness t for s; by (1) its suffix t' is a witness for s' |
| box | `\AA x : F` | for t' ~ s', F holds for the u of (2), hence for t' |
| diamond | `\EE x : F`, ~F closed | `~\EE x : F` is `\AA x : ~F`: second row |
| diamond | `\AA x : F`, ~F closed | `~\AA x : F` is `\EE x : ~F`: first row |

F need not be invariant under stuttering. None of the four combinations was left conservative. The argument is also a comment in the code.

### B8 `src/module/m_elab.ml`, `localize`
The Theorem case uses `hyp_size mu` (2 for a named theorem, as in `hyps_of_modunit`) instead of 1, as the Axiom case already did.

### B9 `src/expr/e_levels.ml`
`check_arg_level` replaces four assertions (prime, strong prime, ENABLED, UNCHANGED). It reports
"Level error: the argument of ' has level 3 (temporal formula), but its level can be at most 1 (state function)" with the location, and raises
`Failure`; exit code 3 as before. The run still stops when the error is in the module. When it appears only after expanding
definitions (`P(a) == a'`, `P(y')`), some paths now report a failed obligation instead of stopping. Seven such modules tried: none reported as proved.

## 2. Tests

Harness of `runtests.sh`; "base" on a checkout of 342a7440 with the base binary.

| Suite | base | new |
|---|---|---|
| soundness, TLAPM parser | 149/149 pass (10 of them `known:`) | 167/167 pass (the same 10 `known:`) |
| fast, TLAPM parser | 170/170 (supplied log) | 187/187 |
| soundness, SANY parser | not run | 167/167 (8 of them rejected by SANY as expected) |
| fast, SANY parser | not run | 186/187, then the failing test's expectation was corrected and `fast/fingerprint` re-run: all pass |

No existing test changed outcome. The supplied `baseline-soundness.log` covers only 118 of the 149 soundness tests, so I re-ran base completely.

New soundness tests (18). On base, twelve of the false theorems are proved; on new, none is:
`substitutivity_temporal_{exists,forall,nested}`, `case_equality_{second_arm,later_guard}`, `levelcomparison_case_second_arm`,
`levelcomparison_capture`, `label_temporal_exists`, `enabled_distinct_variables`, `enabled_cdot_distinct_variables`,
`instance_named_theorem_{shift,hidden_variable}`.
Six already pass on base and guard against wrong versions of the changes: `levelcomparison_temporal_capture` (B2), `new_state_enabled` (B5),
`box_closure_temporal_{exists,forall,negation,negated_forall}` (B7). A HAVE variant for B7 was dropped: the HAVE step fails anyway because no
backend accepts an `\EE` goal, so the test would have shown nothing.

New fast tests (17). Fourteen fail on base: `fast/fingerprint/fingerprint_*` (7; the soundness harness uses `--nofp`, which hides this bug,
so each of these holds a valid and a false theorem and runs tlapm twice), `box_closure_temporal_quantifier`, `case_temporal_equality`,
`label_temporal_quantifier`, `levelcomparison_bound_rename`, `instance_named_theorem`, `level_error_temporal_{prime,enabled}`.
Three pass on both: `new_variable`, `enabled_distinct_variables`, `substitutivity_temporal_quantifier`.
Four inline unit tests were added in `e_temporal_props.ml`.

## 3. Completeness regressions
* B1: state-level arguments of hidden operators under `\EE`/`\AA` (above).
* B2: LevelComparison no longer renames a declaration to an identifier bound inside the goal. It was unsound in general.
* B3: labels that do not list a variable bound by `\EE` are rejected.

## 4. Not done, uncertain
* `src/tlapm.t` (cram test run by `dune runtest src`) fails, and fails in the same way without these changes. All inline unit tests pass.
* With SANY, `P(y)!lab(y)` resolves correctly, but PTL does not prove it from the same formula, because the label stays in the atom's text. The
  positive label test therefore runs with the TLAPM parser only. The code is in `pltl.ml`/`coalesce.ml` (WP-A).
* A hidden pragma with a definition other than TRUE and applied to an argument makes tlapm stop with `Not_found`. Same in base; not investigated.
* LevelComparison still identifies *free* identifiers by name. Two declarations with the same name in scope (possible only with the
  TLAPM parser, SANY rejects it) could be confused. Not tested.
* B4: fingerprints rely on MD5, and hidden bodies are not included by design, so what the backends use of a hidden definition must be listed there
  (now: level, weights, substitutivity). If WP-A makes the front end depend on more, it must be added.
* The semantic arguments are paper arguments, not checked in Isabelle.
* Commits carry the session's attribution trailers (Co-Authored-By, Claude-Session). The work package asked for none; the session's
  own instructions require them. They can be stripped with `git rebase` or `filter-branch` before use.

## Follow-up fixes

After the adversarial review (`/home/user/ee-work/verify/wpB-review.md`). "Old" is cc5c3349, "new" is 2444e540. These replace what section 4
says about LevelComparison and free identifiers ("possible only with the TLAPM parser" was wrong). The six commits below carry no trailers.

    2444e540 Require all bound identifiers in labels in the scope of \EE and \AA
    55ba7aeb Test a label that omits a rigid identifier in the scope of \EE
    02c6262b Compute the substitutivity of definitions that are sequents
    43de5fae Test instances of modules with theorems that have assumptions
    df051308 Compare free identifiers by the position of their declaration
    3c763849 Test LevelComparison with declarations of the same name

### Issue 1: LevelComparison (`src/expr/e_level_comparison.ml`)
* `expr`, case `Ix, Ix`: a declaration shared by both contexts corresponds only to itself. One of the nested sequent is mapped
  position to position (`op_mapping`). The check by name is gone.
* `can_rename`: same level rules as before, plus equal arity. Variables must still have the same name. A target that is a RECURSIVE
  operator or a pragma is refused (it was `assert false`).
* `variables_independent` (not in the review): a NEW VARIABLE may be renamed only to a variable declared after everything non-constant that
  the formula depends on. Otherwise `ENABLED (x' = 1 /\ D' = 2)` with x new and D == (outer x) proves the same formula for the outer x (old proves it).
* `defns`: each LET definition is compared in the scope of the previous ones. Found by reading; the test for it is refused by old too.
* Verified: LcSany (both parsers), Lc7, Lc8, Lc10 (TLAPM parser; SANY rejects these modules) each have a failed obligation; old proves all.
  44 further false variants: none proved by new. Old proves 8 of them; the others are guards. F23 (level error) and F31 (RECURSIVE,
  unsupported by tlapm) stop before the comparison and say nothing.
* Tests: `levelcomparison_{instance_same_name,instance_operator_same_name,shadowed_constant,shadowed_variable,shadowed_definition,
  shadowed_assumption,variable_not_new,let}_stest` and the positive `levelcomparison_same_name_test` (old fails it).
* Completeness lost: a variable renamed to one declared before a non-constant identifier that the formula uses.

### Issue 2: assertion failure (`src/expr/e_substitutive.ml`)
* `compute_substitutivity_array`: a `Sequent` is traversed with the index shifted by each hypothesis, and a parameter occurring in it is not
  substitutive.
* Verified: Crash2 proves 3/3; InstSeq gives 1/3 failed, which is right because its last theorem, TRUE => FALSE, is false.
* Tests: `instance_named_sequent{,_declaration,_cite}_test`, `fingerprint_instance_sequent_test` (a valid and an invalid cited theorem, run twice).
* Citing `Inner(q)!T`: tlapm warns that such theorems are hidden and cannot be cited. `BY Inner(q)!T` alone does not use the theorem, in base either.
  With `DEF Inner!T, Inner!P` it is proved again and works in new; base fails this test (#385).

### Issue 3: labels (`src/expr/e_deref.ml`, `deref_label`)
* If a binder around the label is `\EE` or `\AA`, the label must list every binder around it; otherwise a regular error, exit code 3.
* Test: `label_temporal_missing_parameter_test`.

### Suites

| Suite | TLAPM parser | SANY parser |
|---|---|---|
| fast | 193/193 | 193/193 |
| soundness | 175/175 (10 `known:`) | 175/175 (12 rejected by SANY as expected, 10 `known:`) |

Peterson 71, SimpleMutex 59, EWD840 209, Allocator 123, SimpleEventually 18, TwoPhase 13: all proved, same counts as base.

### Seen, not fixed
* A label that omits a rigid binder with no `\EE` around it (`\A c : \A d : lab(d) :: F`) is still accepted by the TLAPM parser, and by reading the
  code the argument replaces c instead of d. SANY rejects such labels. No false theorem found.
* With SANY, `BY Inner(q)!T` gives the fact `Inner!T` without its argument. The proof then fails; no false theorem found.
