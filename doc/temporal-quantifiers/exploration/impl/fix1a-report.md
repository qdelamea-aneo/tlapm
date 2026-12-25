# Fix 1a — checker of the rules for `\EE` / `\AA` after the red-team audit: report

Worktree `/home/user/wt/fix1a`, branch `ee/fix1a-rules`, base 6cba143e. Not pushed.
Files changed: `src/expr/e_tquant.ml`, `library/TLAPS.tla`, tests. Not touched: `e_tquant.mli` (no signature changed),
`prep.ml`, `p_gen.ml`, `m_elab.ml`.
Tags: [RUN] observed with `/home/user/ee-work/run-fix1a/tlapm`; [READ] from the code; [ARG] hand argument.

Result: all eleven items are done. None of the 42 false theorems written against the changes is proved (40 are in the tree
as soundness tests), and no red-team module newly proves a false theorem (148 modules re-run).

## Suites on the final commit [RUN]

| Check | Before (6cba143e) | After |
|---|---|---|
| soundness (`runtests.sh ... soundness`) | 266 files pass | 306/306 pass (266 + 40 new), 0 errors |
| fast (`runtests.sh ... fast`) | 220/220 | 230/230 (220 + 10 new) |
| `tquant_check_reasons.sh` | 104/105 (see "Found on the way") | 105/105 `ok` (65 + 40 new) |
| inline unit tests of `e_tquant.ml` | 17 | 27, all pass |
| `fast/temporal_quant` with `TLAPM_PARSER_BACKEND=sany` | — | 31/31 (4 of them are `parser: tlapm` and are skipped) |
| the 40 new soundness tests with `--parser sany` | — | 39 fail at exactly one obligation, 1 rejected by SANY (has `sany-rejects:`) |

The fast suite was run on e797b3c7; the three later commits change soundness tests only. Soundness, reasons and unit tests
were run on HEAD.

## Soundness / robustness

**S1 — lambdified ENABLED with a prime left in its body.** `slevel_enabled_lambda`: the body (parameters as constants) must
have level <= 1; level 2 is refused ("contains a prime that the ENABLED does not bind"). [RUN] `W2Prime.tla`: 19/19 proved
before, now 18/19, the failing obligation is the EEElim step of `A1`. Legal forms still pass: `Instance_test` 42/42,
`Prophecy_test` 35/35, and a probe with nested ENABLED under a prime, `ENABLED <<A>>_v`, `ENABLED UNCHANGED`, `(ENABLED A)'`,
WF/SF through `INSTANCE ... WITH x <- y + w` (5 rule steps accepted, as before). Tests: `tquant_eeelim_enabled_lambda_prime_stest`,
one unit test. Open: the soundness test needs the illegal INSTANCE of #213; if the other work package makes tlapm reject that
INSTANCE, the test must be converted (the unit test does not depend on it).

**S2 — ill-formed applications.** New `builtin_arity` / `check_builtin_arity`. `slevel_builtin` refuses a builtin constant
applied to arguments and a constant builtin applied to another number of arguments than its arity; `slevel` (case `Ix`)
compares the declared `Shape_op n` with the number of arguments; `unfold` (case `Apply`) refuses a head that, after
unfolding, is not a LAMBDA of that arity, a builtin with that arity, or a declared operator with that arity (an `Opaque` head
and a parameter of an enclosing LAMBDA are left to `slevel`, which refuses all but the ENABLED wrapper); `safepos` checks the
arity too. [RUN] `B7_illformed_application.tla`: both rule steps accepted before, both refused now.
Tests: `Illformed_refused_test` (5 steps, 4 were accepted before), 2 unit tests.

**S3 — hypothesis constructors.** `make_view` refuses any obligation whose context has a `FreshTuply` (all rules: such a
hypothesis declares several identifiers, so the index arithmetic of the module cannot be trusted either).
`check_assumptions` now matches every constructor: `Fact` inspected; `Fresh ... Bounded` domain checked for WF always (before:
only with `need_si`, so the second form of EEIntro never looked at domains) and for level <= 1 with `need_si`; `FreshTuply`
refused; `Fresh ... Unbounded`, `Flex`, `Defn` assert nothing. Tests: 2 unit tests (both failed before the fix).

**S4 — timeout and size.** (a) `check` reports `Util.Internal_timeout` as "the check did not finish within tlapm's internal
time limit; the formulas ... are probably too large after expanding all definitions". (b) New: the unfolding has a budget of
3,000,000 nodes per obligation (`spend`, field `fuel` of `top`, exception `Too_large`, which is not `Refuse` so that no
"try the other alternative" handler continues). A reference to a definition is charged the cost of its body before the body
is copied, so an exponential expansion is refused in 0.3 s instead of after 5 s, with the same verdict on every run:
"too large after expanding all definitions (more than 3000000 nodes)". Measured use on the existing positive tests: 100 to
2000 nodes. (c) By reading [READ]: the handlers of the file are `with Refuse` (never raised asynchronously), one
`with Failure` around `Subst.normalize`, `show` and `has_witness_mark` (catch-all; they now re-raise `Internal_timeout`,
`Stack_overflow`, `Out_of_memory`), `dump` (debug output only) and `check`, whose every branch except the normal return
gives `Refused`. A lazy value interrupted by the exception re-raises it when forced again. If a second alarm escapes
`check`, `prep.ml` records "internal timeout", a failure. No path turns an exception into `Accepted`.
[RUN] `Blowup.tla`, `C1_blowup.tla`, `U01_blowup.tla`: refused with the new message. Tests: `TooLarge_refused_test`,
`tquant_history_too_large_stest`, 2 unit tests (one arms the real timer for 0.3 s on a check that needs minutes).

**S5 — suppression marker.** Documentation only (TLAPS.tla, "What is NOT checked"). `X03_supp_rule.tla` is still 2/2, as upstream.

## Completeness (each with its argument)

**C1 — hypotheses before the variables of S.** `sequent_fact` returns a new field `lead`; new `occurs_range`, `lower_under`
(index arithmetic: a leading hypothesis occupies a slot under the variables), `missing_lead`, `lead_reason`; `rule_eee`,
`rule_aai`, `rule_eei_eq` require every leading hypothesis to be available. A declaration of another kind before the
variables is refused with "it declares n before the declaration of its variables ... Restate it ... as a step".
Argument [ARG]: `ASSUME P, NEW VARIABLE x, H PROVE C` at a behavior t means: P(t) implies, for all x-variants t' of t, H(t') => C(t').
A rule uses S at some t (sigma for EEIntro-eq, the transported behavior tau for EEElim / AAIntro) and needs P(t). P cannot
mention x. If P is an available fact it holds at t for the reason a side hypothesis does: an untagged usable fact is
WF (and SI where the rule needs it) by the context check, so it holds at tau and at its x-variants; a tagged one holds by INV;
a goal antecedent is checked WF (and SI in EEElim / AAIntro). So the condition is exactly that of a side hypothesis.
A leading hypothesis is deliberately not matched against anything else (conjunct of the body).
[RUN] `ComplInst.tla` 4/4, `I11_inst_direct.tla` 6/6; `I08_chain.tla` still refused, correctly (its lemma concludes `[](x = 0)`,
not the goal). Tests: `LeadingFact_test` (6 theorems, inline instantiated module), `EEElim_refused_test` R6, R7,
`EEElim_leading_message_test`, 2 unit tests.

**C2 — canonical form after beta-reduction.** `unfold`, case LAMBDA head: the result of `Subst.normalize` is unfolded
again. This flattens junctions, rebuilds `[][A]_v`, and applies the head check of S2 to the applications that the
substitution creates. Only definitional identities; no semantic relaxation. [RUN] `K2_beta_not_renormalised.tla` 14/14.
Tests: `OperatorArgument_test`, 1 unit test.

**C3 — nested implications and negation.** New `splittings` (all readings of a formula as antecedents => conclusion);
`split_goal` is the complete one. Used for the goal, the conclusion of S, the body `P => Q` in EEIntro-eq / AAIntro and the
usable fact `B => \EE x : F` (now `B1 => (B2 => \EE ...)` with all antecedents usable). AAElim tries every reading
(an instance may be an implication or a negation; needed to keep `A => ~P(v)` from `\AA b : ~P(b)` accepted).
Argument [ARG, READ `isabelle/PredicateLogic.thy`]: in Isabelle/TLA+ `~F` and `F => FALSE` are both
`IF F THEN FALSE ELSE TRUE`, and `A => (B => C)` and `A /\ B => C` are both TRUE unless A and B are true, when they are
"C is true"; identities also for non-Boolean operands. So a formula holds iff its conclusion holds whenever all antecedents
do, for every reading; every condition on antecedents (SI, WF, availability) is applied to all of them. Only the right-hand
side of an implication is split.
Side change: in EEIntro-eq the same equation `[](x = t)` stated twice counts once (a body `~(H /\ ..)` whose antecedent is
the witness equation produced it twice); two different equations are still refused.
[RUN] `V01.tla` curried, negated: accepted; `H02.tla` V1, V2 accepted. Tests: `GoalForms_test` (16 theorems).

**C4 — EEHistory.** `rule_history` accepts exactly `[h' = g]` or `[C /\ h' = g]` (either order), C by new `changes_any`:
`v' # v`, `v # v'`, `~(v' = v)`, `~(v = v')`, `~UNCHANGED v` for the rest v of the subscript. EEProphecy is unchanged.
Argument [ARG], redone: given s0, s1, ..., put h0 := f(s0). Form 1: h(n+1) := value of g on the step from (sn, h = hn) to
s(n+1); it does not depend on h(n+1) because g is an action (level <= 2) in which h occurs only at current-state positions
(SafePos). Every step satisfies `h' = g`, hence `[h' = g]_w` for any w. Form 2: h(n+1) := that value if v changes, hn
otherwise; a v-changing step satisfies the action, the others leave `<<h, v>>` unchanged; "v changes" is determined by the
behavior since v has no h. `a # b` is `~(a = b)` and `UNCHANGED v` is `v' = v` by definition. Any other conjunct could
constrain the given behavior and is refused. [RUN] `V01` histPlain, `ComplMisc` C2, `ProbeHist` H08 accepted.
Tests: `EEHistory_forms_test` (9), `EEHistory_refused_test` (7 true statements still refused).

**C5 — witness search.** `find_witness` is a depth-first search with a budget of 5000 tests actually made. Pruning by two
necessary conditions: a bound variable that occurs in the body can only be replaced by a variable that occurs in the facts
(EEIntro) or the goal (AAElim) the instance must match; each conjunct is tested as soon as its bound variables are chosen
(AAElim: when body and goal are conjunctions of the same length). The verdict is unchanged: before `accept` the list is
re-checked to be pairwise distinct and taken from `fresh_variables`, and `accept` is applied to the recomputed instance of
the whole body. The pruning can lose a witness, never admit one. [RUN] `K1_many_vars.tla` 2/2.
Tests: `WitnessSearch_test` (5; up to 13 declared and 6 bound variables).

**C6 — WITNESS mark.** `check` appends a note to a refusal when the goal or a usable fact contains `Unprimable`
(`has_witness_mark`, `witness_note`): the term is marked, the mark is not printed, only a constant is accepted.
Test: `Witness_message_test`.

**Documentation (TLAPS.tla).** New paragraph "What is NOT checked" (`-C` does not cover rule steps; OMITTED / suppressed
steps; the rules assume the levels SANY enforces — this also covers levels-semantics F1). Corrected: comparison up to the
form of conjunctions (now true, K2), the ENABLED wrapper (state predicate only if no prime is left). Added: leading
hypotheses, nested implications, EEHistory forms, size limit, tuple declarations, and "Known limitations" with a way around
each: constant parameter before the variable (L2-C2), `[](A /\ B)` against `[]A /\ []B` (L2-C4), one quantifier at a time
(BB-C3), EEClock / EEHistory with one more conjunct (L2-C5), primes distributed over a tuple, order of variables, WITNESS,
RECURSIVE / TLC. `Limitations_test` proves the four ways around (56/56, both parsers). One of them is weaker than one would
like: PTL proves the restated step from the lemma only when the constant at hand has the name of the lemma's parameter;
the text says so.

## Attacks on the relaxations (false theorems; counter-model in each header) [RUN]

All fail at exactly one obligation, for the reason listed in `tquant_reasons.txt`.

- C1 (10): `tquant_eeelim_lead_unavailable`, `tquant_aaintro_lead_unavailable`, `tquant_eeintro_lead_unavailable` (leading
  hypothesis contradictory and not usable), `tquant_eeelim_lead_partial` (one conjunct usable), `tquant_eeelim_lead_shift`,
  `tquant_eeelim_lead_two_shift` (fact about z read as about y if the slot is forgotten), `tquant_eeelim_lead_action_antecedent`,
  `tquant_eeelim_lead_action_assumption`, `tquant_eeelim_lead_constant` (NEW n before the variable), `tquant_eeintro_lead_time`
  (fails at the PTL step that needs the box, as it must). Not in the tree: `ShadowLead.tla` (leading hypothesis about a
  module variable with the name of the variable of the fact): the rule steps are legitimate, PTL refuses the lemma, 12/14.
- C3 (10): `tquant_eeelim_curried_action_antecedent`, `tquant_eeelim_negated_action`, `tquant_eeelim_negated_other_hyp`,
  `tquant_eeelim_negated_quantifier`, `tquant_eeelim_implication_antecedent`, `tquant_eeelim_negated_implication`,
  `tquant_eeelim_curried_extra_hyp`, `tquant_eeelim_curried_fact_premise`, `tquant_aaelim_consequent`,
  `tquant_aaintro_negated_other_hyp`.
- C4 (10): `tquant_history_extra_conjunct`, `_unchanged_positive`, `_double_negation`, `_changes_other`, `_not_equal_other`,
  `_self_update`, `_two_updates`, `_unprimed_update`, `_partial_change`, `_both_change`.
- C5 (8): `tquant_eeintro_search_noninjective`, `_occurring`, `_inconsistent`, `_constant`, `_budget`;
  `tquant_aaelim_search_noninjective`, `_occurring`, `_inconsistent`.

## Red-team modules, before / after [RUN]

All 148 modules of the four directories (fuzz included) were run with the base binary and with the new one
(`scratchpad/fix1a/rt.sh`, results in `rt-before/all.txt`, `rt-after/all.txt`); 2862 obligation records compared.
The 1949 fuzz cases are unchanged. Rule steps whose outcome changed:

| Module, line | Before | After | Statement |
|---|---|---|---|
| levels-semantics/W2Prime 37 (EEElim) | proved | refused | false theorem (S1) |
| unfold-match/B7 12 (EEIntro), 14 (AAElim) | proved | refused | ill-formed (S2) |
| levels-semantics/ComplInst 11 | refused | proved | valid (C1) |
| tag-context-wiring/I11_inst_direct 10 (EEIntro) | refused | proved | valid (C1) |
| unfold-match/K2 20 | refused | proved | valid (C2) |
| blackbox-proofs/V01 10, 14 (EEElim) | refused | proved | valid: curried, negated (C3) |
| blackbox-proofs/H02 8, 13 (EEElim) | refused | proved | valid (C3) |
| blackbox-proofs/C06 17 (EEElim in a SUFFICES) | refused | proved | legitimate instance; the theorem `Bad4` is false and stays unproved (lines 18, 19 fail) |
| blackbox-proofs/V01 21, levels-semantics/ComplMisc 8, ProbeHist 18 (EEHistory) | refused | proved | valid (C4) |
| unfold-match/K1 10 (EEIntro) | refused | proved | valid (C5) |
| tag-context-wiring/U01_blowup 38 | run killed after 300 s | refused in 0.5 s | (S4) |

Modules that are completely proved after and were not before: ComplInst, I11_inst_direct, K1, K2 — all valid.
Still completely proved false theorems, unchanged and outside these files: InstConstProph, I01, I02 (#213, INSTANCE),
I04–I07, S01 (time of a cited fact, `p_gen.ml`), X03 (suppression marker).

## Found on the way

- `tquant_check_reasons.sh` was at 104/105 on the base commit, not 100%: in `tquant_eeelim_seqassm_stest` the step that
  restates the assumed sequent (`BY <1>1, PTL`) is no longer proved since the PTL repair of nested sequents (1 failing
  obligation with the wpC binary, 2 with 6cba143e). I replaced that proof by OMITTED with a comment; the rule step fails for
  the same reason as before. Commit ca65460b.
- A helper script of mine wrote one stray file `/ut.out` (outside every repository). The safety check of the session refused
  its removal; it is harmless and can be deleted by hand.

## Open

- Commit messages carry the `Co-Authored-By:` / `Claude-Session:` lines that the session's instructions require; the brief
  asked for none. They can be stripped without changing any tree.
- S1 soundness test and #213, see S1.
- The budget of 3,000,000 nodes and of 5000 witness tests are constants; no option changes them.
- `safepos` is quadratic in the nesting depth (found when writing the timeout test); only a pathological formula is affected.
- Not done, as instructed: L2-C2, L2-C4, L2-C5, BB-C3 (documented with ways around).

## Commits

```
ca65460b Soundness test seqassm: omit the proof of the restated assumption
a957c4a8 More false theorems against the relaxed rules
e797b3c7 Document what the rules for temporal quantifiers check and do not check
63929581 Say in a refusal that a WITNESS term is marked and the mark not printed
0d319a8e Test the message of a rule after a WITNESS with a non-constant term
56427d21 Search witness variables with pruning and a budget of attempts
c995e10f Tests for the witness search with many declared variables
d2ccd021 EEHistory: accept the update alone, and ~UNCHANGED v for v' # v
ab57a705 Tests for the forms of the action of a history variable
90856dfb Read A => (B => C) as A /\ B => C and ~F as F => FALSE in the rules
c0806fb2 Tests for goals that are nested implications or negations
180b97df Accept hypotheses before the variables of the fact of a rule
37392189 Tests for facts with hypotheses before their NEW VARIABLE declarations
4d4ea6e9 Put the result of a beta-reduction back in canonical form
49af3cb3 Test formulas passed as arguments of defined operators to the rules
cd9be072 Bound the size of unfolded formulas; say so when a check is given up
fe18c925 Tests for rule steps on formulas that are too large to expand
7e6c8d1c Inspect or refuse every kind of hypothesis in the context of a rule
aeab4f89 Unit tests: tuple declarations and domains in the context of a rule
e39cab7a Refuse applications that are not TLA+ expressions
ef378e60 Test rule steps on applications that are not TLA+ expressions
c9929ae8 Refuse an instantiated ENABLED whose body keeps an unbound prime
8e168bba Test an action-level assumption disguised as an instantiated ENABLED
```

Commands: build `/home/user/ee-work/mkrun.sh /home/user/wt/fix1a /home/user/ee-work/run-fix1a`; suites
`/home/user/ee-work/runtests.sh /home/user/wt/fix1a /home/user/ee-work/run-fix1a soundness|fast <log>`; reasons
`cd test/soundness_tests && ./tquant_check_reasons.sh "/home/user/ee-work/run-fix1a/tlapm --cleanfp"`; unit tests
`dune build src/.tlapm_lib.inline-tests/inline-test-runner.exe` then, in `_build/default/src`,
`./.tlapm_lib.inline-tests/inline-test-runner.exe inline-test-runner tlapm_lib -source-tree-root .. -only-test expr/e_tquant.ml`.
Scratch: `/tmp/claude-0/s/196480233481/scratchpad/fix1a/` (`rt-before`, `rt-after`, logs `snd2.log`, `fast1.log`, `reasons2.out`, `tq-sany.log`).
