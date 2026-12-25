# Fix 2 — ENABLED under nested INSTANCE, the rule EEPace, EEIntro with an implication: report

Worktree `/home/user/wt/fix2`, branch `ee/fix2`, base 30874563. Not pushed.
Tags: [RUN] observed with `/home/user/ee-work/run-fix2/tlapm`; [READ] from the code; [ARG] hand argument.
Binaries (under `/home/user/ee-work/`): `run-main` = unmodified upstream; `run-fix2-base` = this branch at 30874563 (made for this work before any change, with its own copy of the library); `run-fix2` = HEAD. `run-fix2-dev` is a second copy of the HEAD binary.

Result. Item 1: the hole is closed at its root in both parsers; 20 false theorems that were proved are no longer proved, among them one that needs neither a rule nor a DEF (LET with INSTANCE, proved by upstream). Item 2: EEPace is added; StutterPace and HourEE are completely proved with both parsers, no OMITTED. Item 3: EEIntro accepts the fact `A => F(v)`. No existing test changed its outcome, and no deliverable of the four experiments changed.

## Suites on HEAD [RUN]

| Check | Before (30874563) | After (HEAD) |
|---|---|---|
| fast (`runtests.sh ... fast`) | 235/235 | 242/242 (235 + 7 new) |
| soundness (`runtests.sh ... soundness`) | 330 files pass | 366/366 pass (330 + 36 new), every exit code 0 |
| `tquant_check_reasons.sh` | 104 `ok` | 128 `ok` (104 + 24 new), nothing else printed |
| inline unit tests of `e_tquant.ml` | 27 | 32, all pass |
| `fast/temporal_quant` with `TLAPM_PARSER_BACKEND=sany` | 31/31 | 38/38 |
| the 36 new soundness tests with `--parser sany` | - | 26 fail at exactly one obligation; 10 are rejected by SANY, as their `sany-rejects:` line says (9 `Unknown operator`, 1 LET INSTANCE) |

Existing tests whose outcome changed: none.
The full suites ran on the final sources; `NestedInstance_test.tla` was edited afterwards (to make it independent of item 3) and `fast/temporal_quant` was run again with both parsers (38/38 each).
Every commit builds; the unit tests pass at each source commit (26, 28, 29, 32 tests). The tests of item 1 are all green from c46abedc on. At 1b924336 all 22 false theorems already fail and `NestedInstance_test` is proved [RUN]; `ReservedName_DEF_test` (1 failing obligation instead of 2 [RUN]) and the reason patterns of the two \cdot tests [READ] wait for the messages of c46abedc.

## Item 1 — ENABLED / \cdot under two levels of INSTANCE

### Root cause, as verified [RUN `--debug inst`, READ]

1. First INSTANCE. `Module.Elab.instantiate` lambdifies the body of the instantiated module (`Expr.Action.lambdify_action_operators#expand`); its last pass, `normalize_lambda_param_names`, writes ENABLED as `Apply (Opaque "EnabledWrapper", [Lambda ...])`. The debug output shows `I!Fair == <>[]?EnabledWrapper(LAMBDA x_1 : ...)`: an unbound name.
2. Second INSTANCE. The same `expand` runs on the body of the middle module. It calls `E_anon.anon#expr ([], cx)` to bind the fresh constants that it has just made, and this binds every `Opaque` name that the context declares. `EnabledWrapper` is then bound to the last declaration of that name: the copy of the dummy definition of TLAPS in the middle module (renamed `R!EnabledWrapper` by `localize`), or the definition of TLAPS in the top module when the middle one does not extend TLAPS, or an operator of the user with that name. With no such declaration the result is `Operator "EnabledWrapper" not found` (obstacle O2 of the experiment). Debug output after the second INSTANCE: `R!I!Fair == <>[]R!EnabledWrapper(LAMBDA ...)`.
3. From then on the wrapper is an ordinary definition with the body FALSE:
   - `unfold` of the rule checker compared the bare name, missed `R!EnabledWrapper`, and unfolded it (route (a));
   - `DEF R!EnabledWrapper` / `DEF EnabledWrapper` / `USE DEF` expand it (route (b), also upstream);
   - the definitions of a LET are expanded without being cited: `~(LET K == INSTANCE WrapMidT IN K!I(v)!En)` is proved by `OBVIOUS` with `run-main` and `run-fix2-base` (default parser). This route was not in the experiment report;
   - `replace_action_operators_with_quantifiers` (ExpandENABLED) tested the bare name of the definition: at two levels it did nothing (incompleteness), and it would have read any definition named `EnabledWrapper` applied to a LAMBDA as ENABLED;
   - `primed_parametric_constant` (`m_elab.ml`) and `E_levels` only knew the `Opaque` form, so at depth 2 the check on primed constants was skipped and \cdot had the level of FALSE.
4. Both parsers: the SANY conversion (`src/sany/sany.ml`) also produces `Opaque` names, which the same `E_anon` binds. There is one root.

### What changed

- `src/expr/e_t.ml`, `e_t.mli`, `src/expr.mli`: `enabled_wrapper_name = "$EnabledWrapper"`, `cdot_wrapper_name = "$CdotWrapper"`, `is_action_wrapper_name`, `is_reserved_wrapper_name` (a name that is, or ends with `!` followed by, `EnabledWrapper`, `CdotWrapper` or an internal name).
- `src/expr/e_anon.ml`, `anon_sg#expr`: an application of an internal wrapper is never bound; only its arguments are anonymized.
- `src/expr/e_action.ml`: the two names come from `E_t`; the case "defined operator named EnabledWrapper applied to a LAMBDA" of `replace_action_operators_with_quantifiers` is removed.
- `src/expr/e_levels.ml`, `src/module/m_elab.ml` (`primed_parametric_constant`): the literal names are replaced by the `E_t` ones. The form is `Opaque` at every depth now, so both functions see it at every depth.
- `library/TLAPS.tla`: the dummy definitions `EnabledWrapper(Op(_)) == FALSE`, `CdotWrapper(Op(_)) == FALSE` are removed; a paragraph documents the special form and the reserved names.
- `src/proof/p_anon.ml`, `usable`/`usdef`: a DEF entry with a reserved name is reported with `Errors.err` and ignored.
- `src/expr/e_tquant.ml`: `unfold` refuses any `Operator`/`Bpragma` definition with a reserved name; `slevel` refuses the \cdot wrapper with its own message; the constant `enabled_wrapper` comes from `E_t`.

DEF of such a name: an error message and no effect (not a fatal error). Reason: this is what tlapm already does for a DEF entry that is not a definition (#280); nothing is expanded, so soundness does not depend on the choice, and the rest of the module is still checked. With SANY, a name without definition is rejected by SANY itself (`Unknown operator`); a name that the user defined is accepted by SANY and then ignored by tlapm in the same way.

Other places that test the names literally (`grep EnabledWrapper|CdotWrapper|enabled_op_name|cdot_op_name src/`): only the ones above. `e_action.ml` lines 219 and 1030 and the two cases of `replace_action_operators_with_quantifiers` match the `Opaque` form, which is now the only one.

### Soundness argument [ARG, READ]

- After the change an instantiated ENABLED or \cdot is `Opaque "$EnabledWrapper"` / `"$CdotWrapper"` applied to a LAMBDA, at every depth of INSTANCE.
- No module can contain these names: both parsers reject `$EnabledWrapper` as an identifier and in DEF [RUN, probes D1, D2].
- `E_anon` is the only function that binds an `Opaque` name to a declaration, and it no longer binds these two. INSTANCE prefixes names of definitions (`tweak` in `localize`), never `Opaque` references.
- Hence no definition is the wrapper, and DEF, USE DEF, LET, `expand_defs`, `unfold` and the backends have nothing to expand. For a backend the wrapper is an uninterpreted operator applied to a LAMBDA, which is how one level of INSTANCE already worked.
- The rule checker gives a level only to the internal ENABLED name (state level, if the body has no prime left); every other `Opaque` application is refused.
- Defence in depth is independent of the above: should the wrapper be bound to a definition again, `unfold` refuses it under any prefix and DEF does not expand it.

### Verification [RUN]

Reproductions, as soundness tests with the auxiliary modules `Wrap*.tla` (separate files: an inline submodule sees the TLAPS of the enclosing module and does not reproduce the prefix):

| Test | from | run-main | run-fix2-base (default / sany) | HEAD (default / sany) |
|---|---|---|---|---|
| `tquant_wrapper_nested_absurd_stest` | STop | 1/39 fail (no EEIntro upstream) | All 39 proved / All 39 proved | 2/39 fail / rejected by SANY (its theorem BadPTL cites `R!EnabledWrapper`) |
| `instance_wrapper_def_stest` | MTop | All 2 proved | All 2 proved / All 2 proved | 1/2 fail / rejected by SANY |
| `tquant_wrapper_nested_minimal_stest` | noTLAPSmid/MTop3 | 1/10 fail | All 10 proved / All 10 proved | 1/10 fail / 1/10 fail |

The original files in `experiments/hidden-refinement/soundness/`, HEAD, default parser: STop 2/39 fail (was all 39), MTop 1/2 (was 2/2), MTop3 1/10 (was 10/10), MTop2 2/12 (was 1/12), MTop4 2/4 (was 1/4), MDirect 2/7 and LTop 3/8 as before.

Attack variants (19 more files; "proved before" = with `run-fix2-base`, default parser; all fail at HEAD):

| Test | Variant | Proved before |
|---|---|---|
| `tquant_wrapper_three_levels_stest` | three levels of INSTANCE, EEIntro | yes |
| `tquant_wrapper_sf_stest` | SF, EEIntro | yes |
| `tquant_wrapper_eeintro_eq_stest` | EEIntro, equational form | yes |
| `tquant_wrapper_eeelim_stest` | EEElim, wrapper in the eliminated fact | yes |
| `tquant_wrapper_local_stest` | LOCAL instance at both levels, outer one parametrised, EEElim | yes |
| `tquant_wrapper_user_operator_stest` | middle module without TLAPS that defines its own `EnabledWrapper`, EEElim | yes |
| `tquant_wrapper_history_cdot_stest` | \cdot in the new value of EEHistory (`h' = IF h' # h THEN h ELSE h + 1`) | yes |
| `tquant_wrapper_eeelim_cdot_assumption_stest` | \cdot action as assumption in the context of EEElim | no: its lemma needs ExpandCdot, which did not work at two levels. With that lemma OMITTED: all 11 obligations proved before, the EEElim step refused now (both parsers) |
| `instance_wrapper_def_notlaps_stest` | middle module without TLAPS, `DEF EnabledWrapper` (MTop4) | yes, also upstream |
| `instance_wrapper_use_def_stest` | `USE DEF`, SF | yes, also upstream |
| `instance_wrapper_expandenabled_def_stest` | `BY ExpandENABLED DEF ..., R!EnabledWrapper` | yes, also upstream |
| `instance_wrapper_autouse_stest` | `ExpandENABLED, AutoUSE` | no |
| `instance_wrapper_cdot_def_stest` | \cdot, `DEF R!CdotWrapper` | yes, also upstream |
| `instance_wrapper_three_levels_def_stest` | three levels, `DEF T!M!EnabledWrapper` | yes, also upstream |
| `instance_wrapper_user_operator_stest` | user operator `EnabledWrapper` in the middle module, DEF | yes, also upstream |
| `instance_wrapper_user_operator_top_stest` | user operator `EnabledWrapper` in the top module, DEF | yes, also upstream (default parser; SANY rejected the clash with TLAPS) |
| `instance_wrapper_local_def_stest` | LOCAL outer instance, DEF | yes, also upstream |
| `instance_wrapper_parametrised_def_stest` | both instances parametrised, DEF | yes, also upstream |
| `instance_wrapper_let_stest` | LET K == INSTANCE ..., `OBVIOUS`, no DEF | yes, also upstream (SANY: LET INSTANCE with ENABLED is not implemented) |

Further probes, not in the tree (`/tmp/claude-0/s/196480233481/scratchpad/fix2/att/D3.tla`): the wrapper reached through EXTENDS then INSTANCE; the same false statement with Isa, Zenon, SMT, `Lambdify`, `ENABLEDrules`, `ENABLEDaxioms`, `ENABLEDrewrites`, `ExpandENABLED, ExpandCdot, AutoUSE, Lambdify`: none proved.

Positive [RUN]: `test/fast/temporal_quant/NestedInstance_test.tla` (63 obligations, both parsers): the true version of the reproduction, `Spec => R!H` with `WF` in the hypothesis, through a middle module with and without `EXTENDS TLAPS`; `R!I(v)!En <=> x # ~x` by ExpandENABLED; the liveness property imported with `R!Live` and re-proved through two levels. With `run-fix2-base` 4 of its obligations fail (ExpandENABLED at two levels; the rules on the middle module without TLAPS).
`NestedInstance_DEF_test`, `ReservedName_DEF_test`: the message of DEF, and a user operator named `EnabledWrapper`.
Tests that rewrite the wrapper legitimately still pass: all of `fast/enabled_cdot` (`Fairness_INSTANCE_test`, the `ENABLED_INSTANCE_*` tests), `Instance_test`, `Prophecy_test`.
Side effects observed: probe `probes/noTLAPS/RingTwoStage` 7/178 failing before, 1/178 now (a backend timeout): O2 is gone. `probes/ChainInst` 3/31 before, 1/31 now.

### Open

- An operator of the user named `EnabledWrapper` or `CdotWrapper` is an ordinary operator, but DEF does not expand it and the rules refuse a formula that needs its definition. This is a restriction, stated in TLAPS.tla.
- Unchanged, seen on the way: an assertion fails (`e_action.ml`, line 370) when a module with `En2(q) == ENABLED <<J(q)!Flip>>_<<x, q>>` (parameter of unknown level inside ENABLED) is instantiated; a crash, not a proof. The SMT encoding refuses the LAMBDA of the wrapper (`Unexpected Lambda constructor`); Isabelle, PTL and ExpandENABLED handle it.
- `tquant_check_reasons.sh` runs under `sh`, whose `echo` stops at `\c`: a message that contains `\cdot` truncates the output that the script reads. The new messages avoid the string; the script itself is unchanged.
- Obligations print the wrapper as `?$EnabledWrapper(LAMBDA ...)`.

## Item 2 — the rule EEPace

### What is accepted (`rule_pace` in `e_tquant.ml`)

Goal, after any antecedents (ignored, as in EEClock and EEHistory): `\EE t : C1 /\ C2 /\ C3`, exactly three conjuncts in any order:

- `t = FALSE` (or `FALSE = t`);
- `[][T /\ D]_S` (or `D /\ T`), with T `t' = ~t` (or `~t = t'`), D `t \/ U` (or `U \/ t`), U one of `v' = v`, `v = v'`, `UNCHANGED v`;
- `[]<><<t' = ~t>>_t`.

S and v are read by `subscript_candidates`, the function of EEHistory: S is a tuple with t exactly once; `<<t, a>>` or `<<a, t>>` gives v = a (or `<<a>>`); `<<t, a, b>>` gives v = `<<a, b>>`. v must not mention t (`lower`), must have strict level at most 1 (`level_at_most`), and the goal must be well formed (`check_wf`). A STATE parameter is accepted as v (its instances cannot capture the bound t); ACTION, TEMPORAL and unknown-level parameters are refused.
Anything else is refused, also valid variants. The 7 theorems of `EEPace_refused_test` are valid and refused: initial value TRUE (valid: take s0, s1, s1, s2, s2, ...), the subscript `t` alone, UNCHANGED of a state function that is not the rest of the subscript, a subscript with one more component, `~t => v' = v`, `<<x', y'>> = <<x, y>>`, a fourth conjunct `[](x = x)`. `~t \/ v' = v` (valid by the same construction as initial value TRUE) is refused too (unit test).

### Soundness [ARG], also in the comment of `rule_pace`

Given sigma = s0, s1, s2, ..., let rho = s0, s0, s1, s1, ...; rho adds stuttering steps only. Let t be FALSE in the first copy of each state and TRUE in the second. Then t = FALSE initially; every step satisfies `t' = ~t` and changes t; a step inside a pair starts with t = FALSE and leaves all other variables unchanged, hence v, which is a state function without t; a step between pairs starts with t = TRUE. So every step satisfies the action (hence `[..]_w` for any w) and is a `<<t' = ~t>>_t` step. The three conjuncts are invariant under stuttering. EEClock follows, since `[A]_<<t, v>>` implies `[t' = ~t]_t` (theorem P10 of `EEPace_test`).

### Wiring

`Method.EEPace` (`method.ml`, `method.mli`: constructor, name, prover string `"eepace"`, which `prep.ml` resolves through `Method.tquant_rule_of_prover`; no change in `prep.ml` was needed); `rule_function` in `e_tquant.ml`; `EEPace == TRUE (*{ by (prover:"eepace") }*)` and the documentation in TLAPS.tla (shape, accepted forms, example, derivation of EEClock). `rule_clock` now shares `is_clock_init`, `is_tick`, `is_clock_fair` with the new rule; its behavior is unchanged (`EEClock_test`, the two `tquant_clock_*` tests).

### Verification [RUN]

- `experiments/prophecy-stuttering/StutterPace.tla`: `PROOF OMITTED` replaced by `BY EEPace`; three comment lines updated; the statement is unchanged (v is `<<x, a>>`, subscript `<<t, <<x, s>>>>`). `All 71 obligations proved` with both parsers (69 before, with the OMITTED step); `--strict` exits with 0.
- `HourEE.tla` (its header comment updated, nothing else): `All 47 obligations proved`, both parsers, `--strict` 0.
- `EEPace_test` (10 theorems, 31 obligations): the accepted forms and EEClock from EEPace. `StutterRefinement_test` (33 obligations): `Spec => \EE m : Fine(m)` for a counter whose increment takes two steps in the fine specification, with EEPace, EEHistory, EEIntro and two EEElim, and the converse. Both parsers.
- 11 false theorems, each with its counter-model in the header, all refused, one failing obligation each, both parsers: `tquant_pace_mentions_bound`, `_mentions_bound_def` (v mentions t, directly and through a definition), `_conjunction` (`t /\ x' = x`), `_always_stutter` (no disjunct t), `_must_change` (`x' # x`), `_other_equation` (`x' = y`), `_no_tick` (`t' = t`), `_extra_conjunct` (`[](x = 0)`), `_extra_action_conjunct`, `_fairness_other` (`<<..>>_x`), `_eventually_stops` (`<>[]t`).
- v of action level cannot be tested from a module: both parsers reject `(x')'` and `UNCHANGED x'` with a level error before any obligation exists. It is covered by a unit test (v = `x'`, `[](x = 0)`, an unknown identifier, parameters of each level).
- Unit tests: "EEPace accepts its formula", "v is a state function without the bound variable", "refuses every other shape" (14 shapes).

### Open

EEStutter and EEProphecyArray of the experiment report are not implemented. The valid variants listed above are refused.

## Item 3 — EEIntro with the fact `A => F(v)`

- Still refused after the goal-splitting change [RUN, `run-fix2-base`]: 5 of the 40 obligations of `EEIntro_implication_test` fail. `splittings` reads the goal and the sequent facts, not a plain usable fact.
- Change: `close_mp` in `e_tquant.ml`, used by `rule_eei_var` only. The available facts are closed under modus ponens: for a usable implication `A => C` all of whose antecedent conjuncts are available, the conjuncts of C become available; repeated, least fixpoint. The refusal message mentions the new case; TLAPS.tla documents it.
- Argument [ARG]: the first form of EEIntro needs `F[v/x]` at the current behavior only, and puts no condition on the antecedents of the goal. The usable facts hold there and the goal antecedents are assumed there, so everything obtained by modus ponens holds there. An implication fires only on what was obtained before, so `P => P` gives nothing; an antecedent is never split or assumed. The other rules are not changed (their facts must also hold at another behavior).
- Tests: `EEIntro_implication_test` (5 theorems: the plain case, nested and reordered antecedents, an antecedent that is a usable fact, a chain; 40/40, both parsers); false theorems `tquant_eeintro_implication_missing_stest` (one antecedent neither usable nor in the goal), `_circular_stest` (`F(v) => F(v)`), `_nested_stest` (`(A => F(v)) => F(v)` with A usable); one unit test with the same cases.
- Open: a usable fact `ASSUME A PROVE F(v)` (a sequent without declarations) is not used in this way.

## The experiments, re-run with HEAD [RUN]

Copies of the four directories, `--cleanfp --toolbox 0 0`, both parsers (`/tmp/claude-0/s/196480233481/scratchpad/fix2/exprun.sh`). "same" = same last line as with `run-fix2-base` for both parsers. No module that was completely proved has lost an obligation.

| Experiment | Module | Obligations | Last line, default | Last line, `--parser sany` | Compared with before |
|---|---|---|---|---|---|
| history-refinement | MinMaxRefine | 287 | All 287 obligations proved. | All 287 obligations proved. | same |
| history-refinement | MinMaxProps | 102 | All 102 obligations proved. | All 102 obligations proved. | same |
| history-refinement | QueueLog | 98 | All 98 obligations proved. | All 98 obligations proved. | same |
| history-refinement | QueueProps | 83 | All 83 obligations proved. | All 83 obligations proved. | same |
| history-refinement | NegQueue | 86 | 13/86 obligations failed. | 13/86 obligations failed. | same |
| history-refinement | NegMinMax | 29 | 5/29 obligations failed. | 5/29 obligations failed. | same |
| machine-closure | CounterMC | 172 | All 172 obligations proved. | All 172 obligations proved. | same |
| machine-closure | ProdCons | 0 | All 0 obligation proved. | All 0 obligation proved. | same |
| machine-closure | ProdConsMC | 66 | All 66 obligations proved. | All 66 obligations proved. | same |
| machine-closure | TwoCountersMC | 62 | All 62 obligations proved. | All 62 obligations proved. | same |
| machine-closure | FairMC | 161 | All 161 obligations proved. | All 161 obligations proved. | same |
| machine-closure | FairMC2 | 65 | All 65 obligations proved. | All 65 obligations proved. | same |
| machine-closure | FairSF2 | 82 | All 82 obligations proved. | All 82 obligations proved. | same |
| machine-closure | CounterFair | 54 | All 54 obligations proved. | All 54 obligations proved. | same |
| machine-closure | ProdConsFair | 107 | All 107 obligations proved. | All 107 obligations proved. | same |
| machine-closure | ToggleSF | 79 | All 79 obligations proved. | All 79 obligations proved. | same |
| machine-closure | CutPoint | 46 | All 46 obligations proved. | All 46 obligations proved. | same |
| machine-closure | NotMachineClosed | 202 | All 202 obligations proved. | All 202 obligations proved. | same |
| prophecy-stuttering | SendIntP | 82 | All 82 obligations proved. | All 82 obligations proved. | same |
| prophecy-stuttering | LossyBatch | 44 | All 44 obligations proved. | All 44 obligations proved. | same |
| prophecy-stuttering | SendSetUndoEE | 211 | All 211 obligations proved. | All 211 obligations proved. | same |
| prophecy-stuttering | ClockCountdown | 87 | All 87 obligations proved. | All 87 obligations proved. | same |
| prophecy-stuttering | StutterPace | 71 | All 71 obligations proved. | All 71 obligations proved. | was 69 with one OMITTED step (report); now no OMITTED |
| prophecy-stuttering | HourEE | 47 | All 47 obligations proved. | All 47 obligations proved. | same count; its lemma Stutter is now proved without OMITTED |
| prophecy-stuttering | SendSetUndoGeneral | 17 | All 17 obligations proved. | All 17 obligations proved. | same |
| prophecy-stuttering | NegControls | 76 | 11/76 obligations failed. | 11/76 obligations failed. | same |
| prophecy-stuttering | NegHour | 47 | 1/47 obligations failed. | 1/47 obligations failed. | same as in the report (1/47) |
| prophecy-stuttering | NegUndo | 211 | 3/211 obligations failed. | 3/211 obligations failed. | same |
| prophecy-stuttering | NegArray | 25 | 2/25 obligations failed. | 2/25 obligations failed. | same |
| hidden-refinement | RefineFIFO | 103 | All 103 obligations proved. | All 103 obligations proved. | same |
| hidden-refinement | HiddenSpecs | 0 | All 0 obligation proved. | All 0 obligation proved. | same |
| hidden-refinement | TwoStageFIFO | 110 | All 110 obligations proved. | All 110 obligations proved. | same |
| hidden-refinement | RingTwoStage | 194 | All 194 obligations proved. | All 194 obligations proved. | same |
| hidden-refinement | Chain | 10 | All 10 obligations proved. | All 10 obligations proved. | same |
| hidden-refinement | Visible | 81 | All 81 obligations proved. | All 81 obligations proved. | same |
| hidden-refinement | AnyEnvironment | 48 | All 48 obligations proved. | All 48 obligations proved. | same |
| hidden-refinement/negative | NegMapping | 110 | 3/110 obligations failed. | 3/110 obligations failed. | same |
| hidden-refinement/negative | NegFairness | 110 | 2/110 obligations failed. | 2/110 obligations failed. | same |
| hidden-refinement/negative | NegCapacity | 110 | 1/110 obligations failed. | 1/110 obligations failed. | same |
| hidden-refinement/negative | NegScope | 18 | 3/18 obligations failed. | 3/18 obligations failed. | same |
| hidden-refinement/negative | NegFuture | 6 | 2/6 obligations failed. | rejected by SANY | same (SANY rejects the module, as in the report) |
| hidden-refinement/negative | NegFuture2 | 10 | 2/10 obligations failed. | 2/10 obligations failed. | same |
| hidden-refinement/negative | NegAll | 25 | 4/25 obligations failed. | 4/25 obligations failed. | same |
| machine-closure/negative/N1-minus-one | CounterMC | 52 | 1/52 obligations failed. | 1/52 obligations failed. | same |
| machine-closure/negative/N2a-back-to-zero-count | CounterMC | 52 | 1/52 obligations failed. | 1/52 obligations failed. | same |
| machine-closure/negative/N2b-back-to-zero-jump | CounterMC | 52 | 3/52 obligations failed. | 3/52 obligations failed. | same |
| machine-closure/negative/N2c-back-to-zero-stay | CounterMC | 52 | 2/52 obligations failed. | 2/52 obligations failed. | same |
| machine-closure/negative/N3a-ss840-direct | CounterMC | 52 | 3/52 obligations failed. | 3/52 obligations failed. | same |
| machine-closure/negative/N3b-ss840-count | CounterMC | 52 | 1/52 obligations failed. | 1/52 obligations failed. | same |
| machine-closure/negative/N4-lamport-17 | CounterMC | 52 | 1/52 obligations failed. | 1/52 obligations failed. | same |
| machine-closure/negative/N5-dead-end | CounterMC | 52 | 1/52 obligations failed. | 1/52 obligations failed. | same |
| machine-closure/negative/N3c-ss840-generic | CounterFair | 54 | 1/54 obligations failed. | 1/54 obligations failed. | same |
| machine-closure/negative/N6-toggle-no-cut | ToggleSF | 79 | 1/79 obligations failed. | 1/79 obligations failed. | same |

## Commits

```
ca0f95bf Add the rule EEPace for stuttering variables
668508f5 Tests for the rule EEPace
410996e8 EEIntro: use the conclusions of usable implications
25aa1dd4 Test EEIntro with a usable fact that is an implication
c46abedc Rule checker: never unfold a definition named EnabledWrapper or CdotWrapper
1b924336 Do not bind the internal form of ENABLED and \cdot to a definition
ebea89b4 Test ENABLED and \cdot under two or more levels of INSTANCE
```

The commit messages end with the `Co-Authored-By:` / `Claude-Session:` lines that the session's own instructions require (as the earlier commits of the branch do); the brief asked for none. They can be stripped without changing any tree.

Commands: build `/home/user/ee-work/mkrun.sh /home/user/wt/fix2 /home/user/ee-work/run-fix2`; suites `/home/user/ee-work/runtests.sh /home/user/wt/fix2 /home/user/ee-work/run-fix2 soundness|fast <log>`; reasons `cd test/soundness_tests && ./tquant_check_reasons.sh "/home/user/ee-work/run-fix2/tlapm --cleanfp"`; unit tests as in `fix1a-report.md`.
Scratch: `/tmp/claude-0/s/196480233481/scratchpad/fix2/` (logs `fast2.log`, `snd2.log`, `reasons2.out`, `tq2.log`, `tq2s.log`, `new-sany.out`, `basecheck.txt`, `exp-final.txt`, `exp-base.txt`).
