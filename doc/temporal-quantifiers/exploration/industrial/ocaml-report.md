# Cleaning of the OCaml code outside the rule checker

Worktree `/home/user/wt/ind-ocaml`, branch `ee/ind-ocaml`, from a035b512. Nothing pushed.
Marks: [RUN] observed by running a command, [ARG] hand argument, [READ] from the code. **Nothing here is [PROVED]** (no proof assistant was used).
Tools of this work (scripts, logs): `/home/user/ee-work/ind/ocaml/`, described in section 8.

## 0. Summary

1. The four soundness holes of `ENABLEDrules` (S1-S4) are closed by one condition on the context of the obligation. Two more forms of the same hole were found and are closed too (section 2).
2. **A new, independent soundness hole, in `ENABLEDrewrites`: `FALSE` could be proved**, on the branch and on upstream, with both parsers [RUN]. Closed. Two weaker defects and an infinite loop of the same pragma are fixed.
3. The items R1-R5, R7, R8 and B1-B3 of the review are done. **R6 (levels by position) is not done**, B4 is done only in part.
4. The refactoring steps 3 to 8 are done, except that the forms of `ENABLED` produced by `INSTANCE` still have reserved names and not a constructor of their own. `e_action.ml` (3176 lines) is now seven modules.
5. New tests without back-ends: 144 checks in tables, and 18 properties that evaluate random obligations in finite models. No open counterexample.
6. Suites at the last commit that changes `src` or `library`: fast 263/263 with both parsers, 461 soundness cases with both parsers, 136/136 reason checks (section 6).

## 1. Commits

| Commit | Subject |
|---|---|
| `a92554f4` | Provenance of hypotheses: a module of its own |
| `3af8cabe` | Expr: one interface per module instead of two |
| `4a1705d2` | ENABLEDrules: check all assumptions of the context, by provenance |
| `9cc14e77` | Rules for temporal quantifiers: domain of an action declaration |
| `2dfec117` | Remove dead code and enable the warnings that find it |
| `54093085` | ENABLEDrewrites: keep the value of ENABLED, not only its truth |
| `94116e50` | Leibniz operators: one analysis, which answers 'no' when it does not know |
| `7015dcb9` | Levels: refuse unsupported expressions with a message, not an assertion |
| `eb4edbbf` | Proof, Module: one interface per module instead of two |
| `d8638251` | INSTANCE in a DEFINE step: load the module, and say that SANY is not supported |
| `2552f20c` | Primed: one module for the symbol of a primed identifier |
| `7e8e27f1` | Split the module about ENABLED and \cdot, and give each notion one place |
| `c6b4e8fb` | Expr.Action: the same rewriting, written once |
| `f36e9490` | Expr.Expand_defs, Expr.Enabled_rules: the same functions, written once |
| `141c8bef` | One structural equality, also for LevelComparison |
| `f5b8d344` | Comments: state what holds, not what was wrong before |
| `aa7d3e89` | Levels: check the subscripts of actions |
| `9380861d` | Tests of the translations: random obligations in finite models |
| `cdfd4958` | Tests of the translations: INSTANCE, and more pointed obligations |
| `619eb5af` | Tests of what is computed about expressions: levels, times, Leibniz operators |
| `3fc504ee` | Interfaces: the contracts of the functions |
| `5d085075` | TLAPS: document ENABLEDrewrites and the condition of ENABLEDrules |
| `63b56ca4` | Tests of fingerprints: two obligations with the same one |
| `b5898e33` | Tests of the translations: goals e' = e |
| `00efd3fd` | Prep: the rewriting that pragmas ask for, as a value |
| `1170fe46` | Test the reason why ENABLEDrules is refused |
| `133ed8e8` | Tests of the translations: sequents, equal names, primed equations |
| `3c6f6d7e` | Tests of the translations: what a declared operator can depend on |
| `ead657b6` | Tests of the translations: sequents in sequents |

Each commit was built and tested on the part it touches (one commit of `test/ocaml` was amended after a build error). The complete suites were run on `9cc14e77` and `1170fe46`, the fast suite also on `141c8bef`; not on each commit.
Exception to "a refactoring does not change behavior": listed in section 4.

## 2. `ENABLEDrules` (S1-S4)

**Condition** (`Expr.Enabled_rules.holds_for_every_next_state`): no assumption of the context, usable or hidden, has a level above 1. The assumptions are those that `Expr.Provenance.assumptions` lists: facts without the property `derived`, and `c \in S` for each `NEW c \in S`. Verdict missing = refusal. The fingerprint contains the verdict, and the magic number of the fingerprint file is increased (its comment says that it is a counter).

**Soundness argument** [ARG], in the comment of the function: let the assumptions hold of a behavior `s`, and replace what comes after its first state by any state `t`. An assumption of level at most 1 still holds, hence so do the derived facts, hence the premise `A => B`, for every `t`.
It relies on the invariant of `derived`, which is not proved.

**Deleted**: the check that followed the structure of the proof, and what only it used (641 lines of `m_elab.ml`).

**New forms of the hole**, found while writing the tests:

| Test | Cause | Before |
|---|---|---|
| `enabledrules_take_stest` | `TAKE c \in {x'}`, same cause as S1 | proved with both parsers [RUN] |
| `enabledrules_declaration_kind_stest` | `NEW ACTION a \in {FALSE}`: the domain is constant, but `a \in {FALSE}` is about the current step. The patch of the review does not see this form [READ] | proved with tlapm's parser, on the branch and upstream [RUN]; SANY rejects the syntax |

The rules for `\EE` and `\AA` had the same gap (they looked at the level of the domain only). I have no false theorem for them [ARG]; they now refuse such a declaration, with a unit test. This is the only change of what `e_tquant.ml` accepts.

**Cost**: a step under a hidden assumption about the next state is refused even if it does not use it. No test or example of the repository is affected.

## 3. New defects found

| Id | Where | Problem | Status |
|---|---|---|---|
| N1 SOUNDNESS | `ENABLEDrewrites` | `ENABLED c` was replaced by `c` for a state-level `c`, but `ENABLED c` is Boolean and `c` need not be. With `ExpandENABLED`: every value is in BOOLEAN, hence `FALSE`, 13/13 obligations. Branch and upstream, both parsers [RUN] | fixed: `c /\ TRUE` unless `c` is Boolean by its form; `enabledrewrites_not_boolean_stest` |
| N2 SOUNDNESS | `ENABLEDrewrites` | `ENABLED CASE` was distributed over the arms when several guards can be true. This proved `(CASE TRUE -> TRUE [] TRUE -> FALSE) \/ (CASE TRUE -> FALSE [] TRUE -> TRUE)`, 39/39 [RUN], which TLA+ leaves open. It is not valid, but consistent as far as I can see [ARG]: I have no proof of `FALSE` from it. If no guard is true and there is no OTHER, the value need not be Boolean, as in N1 | fixed: the condition on the guards becomes part of the result; 2 tests |
| N3 BUG | `ENABLEDrewrites` | infinite loop on `ENABLED (x' = 0 /\ x' = 1)`: each step exchanged the conjuncts. Branch and upstream; tlapm does not even react to SIGTERM then [RUN] | fixed, tested |
| N4 BUG | first-order translation | a subscript of level 2, `[A]_(x')`, stopped tlapm with a failed assertion (found by the random tests) | a message; `subscript_level_test` |
| N5 | tests | two upstream tests stated false theorems, which N1 and N2 made provable: `(ENABLED x) = x` for a variable `x`, and `ENABLED CASE` with guards that are not exclusive | changed (`ENABLEDrewrites_test`, and the fingerprint tests `state_level` and `case_level`) |

N1, N2, N3 and the two holes of section 2 come from upstream and should be reported there.

## 4. Items of the review

| Item | Done | How |
|---|---|---|
| R1, R2 | yes | `Expr.SubstOp`: one analysis of Leibniz operators, all cases listed, "no" when not known; the list of modal builtins is `Builtin.is_modal` |
| R3, R4 | yes | `Expr.Evaluation`: an operator that is a declared state or action operator is not harmless any more; results are kept per run, by the context of the definition (`E_context_memo`), not in a global table |
| R5 | yes | `implication_to_enabled` deleted |
| R6 | **no** | levels still depend on parameters by name. The property "levels" (60 000 cases, where all bound variables have the same names) found no error [RUN] |
| R7 | yes | `Primed` |
| R8 | yes | all kinds of units listed; a recursive or instance definition means "not a constant module" |
| B1 | yes | the code is gone |
| B2 | yes | refusals with a message and a location |
| B3 | with tlapm's parser | a module instantiated only inside a proof is loaded. With SANY this stays impossible: its XML gives neither the module nor the substitution of such an instance. The message now says so. So the `define_instance_*` tests are still not effective with SANY |
| B4 | in part | the analyses visit the body of a LET operator once. The time (18.3 s before, 17.4 s after for the example) is spent elsewhere, mostly in the expansion of the LET itself |
| Warnings | yes | 32 to 36, 38 and 39 are errors in the whole code; 37 stays off because `fpfile.ml` keeps constructors for old files |

**Changes of behavior in the refactoring commits**, all toward refusing or toward the same meaning:
- rigidity is decided by the free identifiers and not by the level, so `ENABLED (c' = c)` is now recognized as constant. This changed the name of one symbol in one example;
- a builtin modal operator passed as an argument, `Op(-+->)`, makes the definition of `Op` expanded in an instantiated module;
- two `LAMBDA`s with parameters of different shapes are not equal;
- some error messages are longer; the reason of a refused `ENABLED` under `\cdot` is no longer the string `Expr.Action`.

**How the absence of other changes was checked** [RUN]: a tlapm that prints what each prover would receive (the obligation after the front-end, and its translation for SMT, Zenon, Zipperposition and LS4), run on 907 modules (`test/fast`, `test/soundness_tests`, `examples`), before and after. "Before" is `9cc14e77`, and `d8638251` for the last three rows. Isabelle's translation is not compared, and only tlapm's parser was used.

| Step | Modules that differ |
|---|---|
| dead code and warnings | 0 |
| Leibniz operators | 0, except the 5 that N1 and N2 change |
| split of `e_action.ml` | 2 (first two points above) |
| all refactoring up to the shared equality | 7 (the previous 2, messages in 3, a conjunction with one element in 2) |
| last commit against the code before the refactoring (after N1-N3) | the same 7 |

## 5. Structure

| New module | Content |
|---|---|
| `Expr.Provenance` | property `derived`; the list of all assumptions of a context |
| `Expr.Wrapper` | the forms of `ENABLED` and `\cdot` that `INSTANCE` produces: names, type, meaning |
| `Expr.Rigid` | "same value in all states", "depends only on the current / next state" |
| `Expr.Evaluation` | where an operator evaluates its arguments |
| `Expr.Wrapper_normal` | settled and clean wrappers, normalization |
| `Expr.Expand_defs` | expansion of definitions that `ENABLED` and `\cdot` must see |
| `Expr.Action` | binding, and quantifiers |
| `Expr.Enabled_rules` | the three pragmas about `ENABLED` |
| `Primed` | the symbol of `x'` |
| `Expr.Eq.expr_with` | the only structural equality outside `e_tquant.ml`; LevelComparison is that function with a renaming |

`expr.mli`, `proof.mli` and `module.mli` repeated the interface of every module. They are now lists of aliases, so each contract is written once.
`E_decl` of the plan was not made: identity of declarations is now in one place each (`operator_at` in LevelComparison, unique names in `Coalesce`), but not in a common module.

**Lines** (`.ml`, before and after):

| File | Before | After |
|---|---|---|
| `expr/e_action.ml` | 3176 | 273 |
| `expr/e_tquant.ml` | 3097 | 3061 |
| `backend/prep.ml` | 2120 | 1916 |
| `module/m_elab.ml` | 1734 | 1057 |
| `expr.mli` | 1069 | 31 |
| `expr/e_level_comparison.ml` | 824 | 116 |
| `expr/e_substitutive.ml` | 331 | 212 |
| `expr/e_eq.ml` | 198 | 197 |
| `frontend/coalesce.ml` | 778 | 673 |
| `frontend/action.ml` | 277 | 160 |
| `expr/e_leibniz.ml` | 146 | 0 |
| `expr/e_tuply_declarations.ml` | 1101 | 952 |
| `expr/e_levels.ml` | 1160 | 1148 |
| `module.mli` | 186 | 17 |
| `proof.mli` | 160 | 13 |
| `expr/e_expand_defs.ml` | 0 | 320 |
| `expr/e_enabled_rules.ml` | 0 | 391 |
| `expr/e_evaluation.ml` | 0 | 163 |
| `expr/e_wrapper_normal.ml` | 0 | 131 |
| `expr/e_wrapper.ml` | 0 | 118 |
| `expr/e_rigid.ml` | 0 | 93 |
| `expr/e_provenance.ml` | 0 | 94 |
| `expr/e_context_memo.ml` | 0 | 20 |
| `frontend/primed.ml` | 0 | 17 |

Whole of `src` (with interfaces): 3172 lines added, 8208 removed. `test` and `library`: 2243 added, 15 removed.
`e_action.ml` before corresponds to `e_action`, `e_expand_defs`, `e_enabled_rules`, `e_evaluation`, `e_wrapper_normal`, `e_wrapper` and `e_rigid` now: 1489 lines instead of 3176.

## 6. Suites

[RUN] At commit `1170fe46`; the later commits change only `test/ocaml`.

| Suite | tlapm's parser | SANY |
|---|---|---|
| fast | 263/263 | 263/263 |
| `*_test` in `soundness_tests` | 29/29 | 29/29 |
| soundness (each false theorem has an unproved obligation) | 461/461 | 461/461, of which 56 are rejected by SANY as the tests expect |
| reasons of refused rules for `\EE` | 136/136 | not run |
| unit tests, cram test, tests of the LSP server | pass | |

Reference before: 259, 28, 447, 136. An earlier run of all suites, at `9cc14e77`, also passed.
One regression was found and corrected on the way: a check of the level of `A` in `[][A]_v` stopped tlapm before the rules for `\EE` could give their own reason (`tquant_eeelim_tsublax_stest`).
The machine was shared (load 8 to 15), and a time-out can make a soundness test pass wrongly. For the old tests this is excluded in another way: the provers receive the same input as before, except in the modules listed in section 4 (comparison with tlapm's parser). The new tests were also run alone. I did not rerun the others alone.

## 7. Tests added

- **Regression**, in `test/soundness_tests`: 11 `enabledrules_*_stest` (6 reproducers and the control of the review, 4 new), 3 `enabledrewrites_*_stest`, and `instance_all_pragmas_test`, which uses every pragma as `T!P` on a false theorem (23 of 23 refused). In `test/fast`: contexts in which `ENABLEDrules` is accepted, contexts in which it is refused with the right reason, an instance only inside a proof, levels of subscripts.
- **Tables**, `test/ocaml/expr_test.ml`: 144 checks for `Expr.Rigid`, `Expr.SubstOp`, `Expr.LevelComparison`, on definitions written in TLA+.
- **Properties**, `test/ocaml/property_test.ml`. `semantics.ml` evaluates expressions in models with three values, and behaviors that end in a loop. If a random obligation is false in a model, its translation (`Action`, `Pltl`) must be false for some interpretation of its symbols. Value-preserving rewritings (`ExpandENABLED`, binding, normalization, `ENABLEDrewrites`, `ENABLEDaxioms`) must keep the value. `I!D` of a module elaborated from its text must have the value that the substitution gives. Also: levels, rigidity, times, Leibniz arguments, fingerprints.

`dune runtest` runs 300 cases of each property (about 4 s in all). Longer runs, 20 000 to 100 000 cases for each property, found N4 and one imprecise answer of `Expr.Rigid.is_next_state` (harmless, fixed). One other counterexample, after 270 000 cases, came from the test itself: its model let a declared operator depend on a variable declared later. It is corrected. Nothing else was found [RUN].

**Do these tests find bugs?** I reintroduced known kinds of bugs, one at a time (`mutate.py`):

| Bug | Found |
|---|---|
| every argument is Leibniz | yes |
| variables are arguments of symbols | yes |
| symbol in the scope of a variable it depends on | yes, 2 in 60 000 |
| a hidden state-level definition is constant | yes |
| a `LAMBDA` parameter is rigid | yes, 1 in 300 000 |
| a prime distributes over any operator | yes, 2 in 300 000 |
| declarations with the same name (first order, PTL) | yes |
| PTL: time of `c \in S` | yes |
| PTL: a variable takes a name that occurs in the sequent | yes, 14 in 200 000 |
| PTL: polarity of a nested sequent | **no** |
| `ENABLED`: order of the shifts, shared symbols, definitions not expanded, wrong level under a prime, arguments not expanded, primes dropped (6 mutants) | yes |
| `ENABLEDrewrites`, `ENABLEDaxioms`: 8 mutants, among them N1 and N2 | yes |
| `INSTANCE`: every wrapper is clean; primes in wrappers dropped; arguments evaluated where written | yes |
| `INSTANCE`: constants, or definitions, of the module are rigid; every wrapper is settled | **no**: this needs `I(a) == INSTANCE` or an instance of an instance, which the tests do not generate |

The counts show the limit of the 300 cases of `dune runtest`: most of these bugs need a run with 10 000 cases or more. The four that are not found are covered only by the tests of `test/soundness_tests` (`nested_sequent_*`, `instance_*`) [READ].

**Limits**: no `\EE`, no records, functions or arithmetic, no nested `INSTANCE`, no hidden assumptions, an operator that is not Leibniz is never passed to an instantiated definition. A property that holds on random cases is not a proof.

## 8. What remains

1. R6, levels by position.
2. `e_tquant.ml` keeps its own equality (`eq`) and its own levels, on purpose: the verified checker will replace it.
3. A constructor for the wrappers instead of reserved names. The names are now used in `e_wrapper.ml` and `e_tquant.ml` only.
4. Unit tests of `m_elab.ml` and `prep.ml` beyond what the properties cover; Isabelle in the comparison of translations.
5. The invariant of `derived` is stated, not proved. `ENABLEDrules` and the rules for `\EE` both depend on it.
6. `NEW ACTION a \in S` is accepted by tlapm's parser and not by SANY. Refusing it in the parser would be simpler; a fast test uses the form with `STATE`.

**To continue**, in `/home/user/ee-work/ind/ocaml/`:
- `quick.sh`: build, unit tests, cram test; `one.sh FILES`: one line per file and parser;
- `snap.sh` then `suites.sh fast:default:4 soundness:sany:6 ...`: suites on a frozen copy, results in `done.txt`, logs in `logs/`;
- `dumpbuild.sh TREE NAME`, `dumprun.sh NAME default`, `dumpcmp.sh A B default`: comparison of the translations;
- `mutate.py COUNT [NAMES]`.
