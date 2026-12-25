# WP-B: adversarial review

Reviewed: `/home/user/wt/wpB`, 342a7440..cc5c3349. Verdict: **REJECT until issues 1 and 2 are fixed.** The rest of the package held up.

"base" is `/home/user/ee-work/run-main/tlapm`, "new" is `/home/user/ee-work/run-wpB-verify/tlapm` built from the branch.
Reproductions are in `/home/user/ee-work/verify/wpB/repro/`; run them there with `<bin> [--parser sany] --cleanfp --toolbox 0 0 File.tla`.

## Issues

### 1. BLOCKER: LevelComparison still proves FALSE, also with SANY (`LcSany.tla`)
Not a regression (base proves it too), but it is in the function B2 rewrote. The report says the free-identifier confusion is "possible only
with the TLAPM parser" and "not tested". That is wrong.

    ---- MODULE M ----
    CONSTANT k
    D == k
    LEMMA T == ASSUME NEW CONSTANT c PROVE k = D
    BY DEF D
    ====
    CONSTANT c
    I == INSTANCE M WITH k <- c
    LEMMA Bad == ASSUME NEW CONSTANT d PROVE d = I!D
    BY I!T, LevelComparison
    THEOREM FALSE     \* 1 = I!D and 2 = I!D, both BY Bad

Result: "All 13 obligations proved", new and base, both parsers.
Cause: the instantiated fact is `ASSUME NEW c PROVE c_outer = I!D`. `get_hyp` returns names, so `op_mapping` renames the outer `c` to `d`, and
`check` accepts this because the inner sequent declares some identifier called `c`.
With the default parser, shadowing gives the same hole without INSTANCE; all are proved by new and base:
- `Lc7.tla`: constant shadowed in a step's ASSUME; ends in THEOREM FALSE.
- `Lc8.tla`: `x = 0, NEW VARIABLE x |- x = 0` (Kvariable case).
- `Lc10.tla`: two `DEFINE P` in one proof (Kdefinition case); ends in THEOREM FALSE.

Fix: identify free identifiers by declaration position, as was done for bound ones. The two contexts share a prefix (the hypotheses before the
fact). With pos = size cx - n: if pos1 is in the shared prefix, require pos1 = pos2. Otherwise the identifier is declared in `inner_hyps`: key
`op_mapping` on pos1 and store pos2. The by-name `check` is then unnecessary.

### 2. BLOCKER (regression): assertion failure in every module with a parametrised INSTANCE of a module that has a named ASSUME/PROVE theorem (`Crash2.tla` + `M2.tla`, `InstSeq.tla`)

    ---- MODULE M2 ----                         ---- MODULE Crash2 ----
    EXTENDS TLAPS                               EXTENDS TLAPS
    VARIABLE v                                  Inner(w) == INSTANCE M2 WITH v <- w
    THEOREM T == ASSUME v = 1 PROVE v = 1       Spec == \EE q : Inner(q)!Spec
    OBVIOUS                                     THEOREM 1 = 1
    Spec == [](v = 1)                           OBVIOUS

base: all obligations proved. new: `File "src/expr/e_substitutive.ml", line 149, characters 8-14: Assertion failed`; tlapm stops, with both parsers
and with `--nofp`. The failure hits any obligation after the INSTANCE, even one that does not use the instance.
Cause: B4 calls `Expr.SubstOp.compute_subst` on the whole obligation when fingerprinting. The hidden definition `Inner!T` is
`Lambda (w, Sequent ...)`, and `compute_substitutivity_array#hyp` is `assert false` ("sequents do not occur in expressions").
This is the refinement idiom that B8 is meant to support. The B8 tests miss it because their named theorem is just `TRUE`.
Fix: handle `Sequent` in `compute_substitutivity_array#expr` (conservatively `r := false`, or traverse with correct index shifts), and add this
module to test/fast. An unnamed ASSUME/PROVE theorem does not trigger it.

### 3. MINOR: label that omits a rigid binder outside `\EE` (`Lab2.tla`)
`P(a) == \A c : \EE x : lab(x) :: F`: the new check only demands the Flex binders. `P(y)!lab(y)` passes, but `apply_largs` consumes the outermost
quantifiers first, so by reading the code `y` replaces `c` and the placeholder `\A` for x survives as a rigid quantifier. The comment "always
instantiated" is therefore not true. I found no false theorem from it. SANY rejects such labels; TLAPM parser only.
Fix: when a Flex binder is present, require the label to list every enclosing binder.

### 4. MINOR: report inaccuracies and test gaps
- The claim about the LevelComparison leftover is wrong (issue 1).
- No test has a named theorem with assumptions under a parametrised INSTANCE (issue 2).

### Pre-existing, not caused by the package
- `N6.tla`: `BY ENABLEDrewrites` on nested ENABLED does not terminate (over 18 minutes, ignores SIGTERM); base gives no result in 90 s either.
- `Unexpected exception` from a backend encoding on `{x : x \in {1}, z \in {2}}` and on `s' = s` for a NEW STATE; same in base.

## Review by item

| Item | Judgement |
|---|---|
| B1 | Correct. False variants through LET, LAMBDA arguments, nested binders and `\AA`, with SMT, Zenon and Isabelle: none proved (base proves 6) |
| B2 | CASE and `Tquant` in `E_eq` correct; bound identifiers in LevelComparison correct; free identifiers wrong (issue 1) |
| B3 | Correct when the label lists all binders, including nested `\EE`, LET and permuted arguments (issue 3 otherwise) |
| B4 | No collision found in 27 pairs (valid theorem, then false one; in 7 of them the valid one is not proved either, so only 20 are informative); introduces issue 2 |
| B5 | Confirmed: SANY maps NEW VARIABLE to Flex in the base |
| B6 | Correct. False variants with nested ENABLED, two parameters, both conjunct orders: none proved (base proves 3). Merging by name in `collect_*` is conservative: it can only create intersections |
| B7 | I re-derived all four combinations; the suffix and prefix-extension arguments hold. 14 false or unprovable variants not proved; the valid `~>` one is |
| B8 | Correct, also for nested parametrised instances, USE/HIDE in the instance and unnamed theorems |
| B9 | Correct; a regular error instead of an assertion failure |

## Suites and completeness

| Run (new) | Result |
|---|---|
| soundness, TLAPM parser | 167/167 pass (10 `known:`) |
| fast, TLAPM parser | 187/187 pass |
| soundness, SANY parser | harness exit 0, no error (8 rejected by SANY as expected) |
| fast, SANY parser | 187/187 pass |

Supplied baseline: fast 170/170; its soundness log covers only 118 tests, exit 0. The added cases are the 17 fast and 18 soundness tests of the
branch; no existing test changed outcome.
Examples, base against new, same counts: Peterson 71, SimpleMutex 59, EWD840 209, Allocator 123, SimpleEventually 18, TwoPhase 15 and Paxos 304
obligations, all proved; Bakery 4/76 and AtomicBakery 5/108 fail in both. Fingerprinting has no material cost (runs from stored results: at most 1.1 s).
`dune runtest src`: `src/tlapm.t` fails, as reported. I did not check that it also fails on base.

I did not modify any tracked file; the untracked `test/test_reports/` that the harness creates was removed.
