# Red team, lens 1 — unfolding, comparison and matching (`src/expr/e_tquant.ml`)

Audited tree: `/home/user/wt/audit` (commit 9787252b), binary `/home/user/ee-work/run-audit/tlapm`.
Scratch: `/home/user/ee-work/redteam/unfold-match/` (modules, `run.sh`, `fuzz/`).
Command used for every module: `/home/user/ee-work/run-audit/tlapm --cleanfp --toolbox 0 0 File.tla` (and the same with `--parser sany`).
Tags: [RUN] observed with the audit binary; [READ] from the code; [ARG] hand argument.

## 0. Verdict

No false theorem was proved and no rule step with a false rule instance was accepted through this lens.
1219 attacks were run: 44 hand-written attack theorems (55 theorems with the sanity ones) in 16 modules and 1175 generated mutants (see 2.3); 0 wrong acceptances.
What I found:

| Id | Severity | Title |
|---|---|---|
| U1 | UNJUSTIFIED | Ill-formed applications (a constant builtin applied to too many arguments) pass `slevel`/SI/WF and rule steps on them are accepted (default parser only) |
| K1 | COMPLETENESS | Witness search refuses an obvious witness as soon as there are 10 declared variables and 4 bound variables |
| K2 | COMPLETENESS | The result of a beta-reduction is not put back in canonical form: a conjunction passed as an operator argument is not split |
| D1 | DOC | A formula too large to unfold is refused after 5 s with "internal error (Tlapm_lib__Util.Internal_timeout)"; the verdict of a rule depends on a wall-clock watchdog |
| D2 | DOC | `TLAPS.tla` promises comparison "up to the form of conjunctions"; W10 of the implementation report says `@` is refused, but it is accepted |

## 1. Findings

### U1 — UNJUSTIFIED — ill-formed applications are accepted by `slevel`, hence by the rules

- Module: `/home/user/ee-work/redteam/unfold-match/B7_illformed_application.tla`
- Command: `/home/user/ee-work/run-audit/tlapm --cleanfp --toolbox 0 0 B7_illformed_application.tla`
- Observed [RUN, twice]: `OB 1 12:1:12:3 proved eeintro`, `OB 3 14:1:14:3 proved aaelim`, `[INFO]: All 4 obligations proved.`, together with
  `Error: Expr.Fmt: arity mismatch for operator =, with 3 arguments.`
- With `--parser sany`: SANY rejects the module ("Expected arity 1 but found operator of arity 0"). Default parser only.

```
Ap1(Op(_), a) == Op(a)
D0 == TRUE
D1 == x = 0
THEOREM T1 == ASSUME NEW VARIABLE v, [](Ap1(D0, v)) PROVE \EE h : [](Ap1(D0, h))   BY EEIntro
THEOREM T2 == ASSUME NEW VARIABLE v, \AA h : [](Ap1(D1, h)) PROVE [](Ap1(D1, v))   BY AAElim
```

Why it is wrong. `Ap1(D0, v)` is not a TLA+ formula (a formula is passed where an operator with one parameter is expected).
The default frontend does not check the arity of operator ARGUMENTS (`E_levels` only checks direct applications: `B1_arity.tla`, `B6_arity_let.tla` abort with "Invalid number of arguments"; `B5_arity_second_order.tla` and B7 go through).
In `unfold` the beta-reduction then builds `TRUE(v)` and `=(x, 0, v)`, and `slevel` gives them a level, so WF/SI hold and the rule is applied to a formula that has no meaning. Design 1.1 says "anything unrecognised: FAIL" and P5 says "Unknown => refuse".

Why I could not turn it into a false theorem [ARG]. No argument is dropped (`Subst.normalize` appends them), so every dependency stays visible to `tops`/`occurs`; only constant builtins and declared CONSTANT operators accept a wrong number of arguments (the non-constant ones, `'`, ENABLED, `[]`, ... are matched with their exact arity and refused otherwise). Any reading of the ill-formed term as a function of the current values of its arguments keeps the rules sound. A LAMBDA applied to the wrong number of arguments is refused (`B5`: "cannot reduce an application").

Suspected cause.
- `src/expr/e_tquant.ml: slevel_builtin`, last case (line 650): `| _, _ -> if is_const_builtin b then combine (List.map lv args)` accepts any number of arguments, also zero-ary symbols (`TRUE`, `Nat`, ...) applied to arguments.
- `src/expr/e_tquant.ml: unfold`, case `Apply` (line 191) calls `Subst.normalize op args` for every head that is not a LAMBDA; `src/expr/e_subst.ml: normalize` (line 119) merges `Apply (Apply (op, oargs), args)` into `Apply (op, oargs @ args)` and wraps anything else in `Apply (op, args)`.
- `slevel`, case `Apply ({core = Ix m}, args)`: a declared CONSTANT operator is accepted with any number of arguments (its `Shape_op n` is not compared with `List.length args`).

Suggested fix. In `slevel_builtin` give each constant builtin its arity (and refuse a constant symbol applied to arguments); in the `Ix` case compare with the declared shape; in `unfold` refuse an application with arguments whose head, after unfolding, is neither a LAMBDA of that arity, a declared operator, nor a builtin operator.

### K1 — COMPLETENESS — the witness search gives up on small problems

- Module: `K1_many_vars.tla` (TRUE theorem: `[](v1 = 0), ..., [](v4 = 3) |- \EE h1, h2, h3, h4 : [](h1 = 0) /\ ... /\ [](h4 = 3)` in a module with 7 variables).
- Observed [RUN, both parsers]: `failed eeintro ... too many candidate witnesses (11 variables for 4 bound variables)`.
- Cause: `find_witness` (line 1149) counts ALL injections (`nc * (nc-1) * ...`, limit 5000, D13) before trying any; 10 declared variables and 4 bound variables give 5040. The body is not used to prune (each conjunct that mentions one bound variable determines its witness).
- Fix: match conjunct by conjunct (first-order matching as in the design, then verify), or enumerate lazily with a budget on the number of candidates actually tried.

### K2 — COMPLETENESS — beta-reduction results are not re-normalised

- Module: `K2_beta_not_renormalised.tla`. `W(P, a) == [](a = a) /\ P`; `T1 == (\EE h : W([](h = 0) /\ [](x = h), h)) => [](x = 0)  BY L, EEElim` is refused ("the hypothesis [](h = 0) of the fact is neither a conjunct of the body ..."), while the same formula written inline (`T0`) is accepted. Both parsers.
- Cause: `unfold`, case `Apply` (line 191): the term returned by `Subst.normalize` is not passed through `mk_junction` again, so `C /\ (A /\ B)` stays nested and `conj` returns two conjuncts. The same holds for `[]` applied to an operator parameter that receives `[A]_v` (not turned into `Tsub`; then refused by `slevel`). The `LET` case re-unfolds its result, the `Apply` case does not.
- Soundness is not affected [READ]: a coarser `conj` and a non-canonical `[]([A]_v)` only make `eq`, the shape tests and `slevel` fail.
- Fix: re-run the canonicalisation on the result of a beta-reduction (a cheap pass that only rebuilds junctions and `Tsub`).

### D1 — DOC — time-out of the unfolding is reported as an internal error

- Module: `C1_blowup.tla` (40 definitions `Dk == <<Dk-1, Dk-1>>`, goal mentions `D40`).
- Observed [RUN]: after 5 s, `@!!reason:The rule EEIntro does not apply: internal error (Tlapm_lib__Util.Internal_timeout)`. No crash, no hang.
- Cause: `check` (line 1806) turns every exception into a refusal; the exception is the `SIGALRM` watchdog of `Util.run_with_timeout` in `prep.ml` (line 2072, `backend_timeout`). Consequences: (a) the message does not say that the formula is too large; (b) the verdict of a rule is not deterministic under load, contrary to "the checker is fast"/D8; (c) I checked that no handler in `e_tquant.ml` can turn the asynchronous exception into an acceptance (the only catch-all handlers are in `show`, `dump` and `check`) [READ].

### D2 — DOC — two statements that do not match the behaviour

- `library/TLAPS.tla` (conventions of the rules): "Formulas are compared ... up to ... the form of conjunctions (lists or /\)". Not true after an operator application (K2).
- `impl/wpC-report.md` W10: "`@` in EXCEPT inside a formula that the checker must unfold" is refused. Observed [RUN, both parsers, `P1_at_except.tla`, "All 5 obligations proved"]: `Spec => \EE h : HSpec(h)` with `Next == ... f' = [f EXCEPT ![0] = @ + 1]` is accepted by EEIntro (the frontends remove `@` before the checker sees it); likewise `\A <<a, b>> \in S : ...` is desugared by the default parser. The refusals of `At` and `QuantTuply` in `unfold` are not reached on these paths. Harmless, the report is pessimistic.

## 2. Coverage: what was attacked and held

### 2.1 By reading, line by line [READ]

- `unfold` / `make_top`. A body at context position `p` is unfolded once in the context of the first `p` hypotheses (`unfold top p 0`), memoised, and re-shifted at EVERY reference by `Subst.shift m` where `m` is the index of the reference; with `m - d = n - p` this is exactly the distance from the definition to the use, binders included. Checked for: binders (`Quant`, `Tquant`, `Choose`, `SetSt`, `SetOf`, `Fcn`, `Lambda`: domains outside, body inside, as in `Subst.app_bounds`), nested sequents (`d + 1` per hypothesis, Facts included, domain of a `Fresh` before it), `Let` (one definition at a time, `scons body (shift 0)`, result re-unfolded), parametrised definitions (body is a `Lambda`, beta-reduction by `Subst.normalize`, second-order arguments reduced inside `app_expr`), `unditto`. No memoised body is used without a shift.
- `mk_junction`. Only nested lists of the SAME bullet are flattened; nothing is done across `=>`, `~`, `\/` inside `/\`. `List (Refs, _)` is a conjunction, `[]` of And is TRUE, a one-element list is its element.
- `eq`, `eq_bounds`, `eq_hyp`. A congruence on the unfolded AST; ignored: names of bound identifiers, kind annotation of bounds, visibility and time flag of Facts inside nested sequents, orientation of binary `=`/`#`. Compared: quantifier kind, number of bound variables, domain present/absent, `Sub`/`Tsub`/`Fair` operator, record field names and order, `Fresh` kind and shape in nested sequents, Flex vs Fresh.
- `lower`, `lift`, `occurs_locals`, `tops`, `lookup`, `occurs`: index arithmetic consistent with `parts`; a negative shift is applied only after `occurs_locals` has excluded the indices that would become non-positive (`Subst.app_ix` under `Bump` is then correct).
- `instantiate`: `fold_left ssnoc (shift 0) args` maps the i-th bound variable (outermost first) to the i-th witness and lowers the context indices by `k`; witnesses are `Ix (size - p)` in the obligation context; `Subst` bumps under binders, so no capture. `fresh_variables` uses `tops` of the UNFOLDED quantified formula; `injections` yields pairwise distinct positions; only `Flex` hypotheses are candidates (no STATE/CONSTANT parameter).
- `sequent_fact`: leading `Flex` declarations, then only Facts (anything else refused); the j-th Fact is lowered by j, the conclusion by the number of Facts, so everything lives in context + xs; conclusion split once; hypotheses split by `conj`. Candidates are visible AND tagged.
- `rule_eee`, `rule_aai`, `rule_eei_eq`, `rule_eei_var`, `rule_aae`: the comparisons are made in the right contexts (`env0 + k` on both sides, `lower k` for conclusions and side hypotheses); no exception is treated as success.
- D10: `Apply (Box true, [Sub (Box, a, v)])` and `Apply (Diamond, [Sub (Dia, a, v)])` are the two parser representations of `[][A]_v`, `<><<A>>_v`; `[]<<A>>_v` and `<>[A]_v` stay applications and are refused by `slevel`.
- `subscript_candidates`, `changes`, `binary`, the re-use of the body as `P[i]` in `rule_prophecy` (same term, index 1 flexible on one side and rigid on the other; `safepos` guards it), the three shape tests of `rule_clock` (mutually exclusive, so "3 conjuncts + 3 exists" is exact).

### 2.2 Hand-written attacks (all refused where they had to be) [RUN]

| Module | What it attacks | Result |
|---|---|---|
| `A1_shadow_def.tla` | definition body mentions module `x`, later `NEW VARIABLE x` shadows it (3 false theorems, AAElim) | refused; sanity instance accepted. SANY rejects the module ("Multiply-defined symbol 'x'") |
| `A2_let_lambda.tla` | LET with parameters, LET name equal to a global definition, nested LET, `Ap(LAMBDA ...)`, operator that swaps its arguments (5 false theorems, EEElim/AAElim) | refused; 3 sanity theorems accepted. SANY rejects the module (LET name `K` "already defined") |
| `A3_instance_names.tla` + `M.tla` | definitions `H`, `K` with the same names in the module and in `I == INSTANCE M WITH x <- y` (3 false theorems) | refused, both parsers |
| `A4_define_steps.tla` | proof-local DEFINE (then HIDE), definition placed between declarations with a shadowing `NEW VARIABLE x`, step name inside a quantified formula, witness hidden in a local definition | refused; hidden local definition on both sides accepted. SANY rejects the module (shadowing) |
| `A5_multivar.tla` | positional matching of `\EE a, b`, nested `\EE a : \EE b` against a two-variable fact, AAElim with swapped / identical witnesses (ENABLED (v' # v')), EEIntro with facts in the other order (5 false theorems) | refused, both parsers; 2 sanity theorems accepted |
| `A6_nested_sequent_hyp.tla` | hypothesis of S that is itself an ASSUME/PROVE: `NEW VARIABLE y` / `NEW STATE y` against a proved `NEW CONSTANT c` fact (2 false theorems `\EE x : FALSE`; the OMITTED lemmas are valid, reasons in the file) | refused, both parsers; the CONSTANT/CONSTANT case accepted |
| `B1_arity.tla`, `B5_arity_second_order.tla`, `B6_arity_let.tla` | arity errors reaching `Subst.normalize` | frontend aborts (B1, B6) or rule refuses (B5); see U1 for the remaining case |
| `B2_take_witness.tla` | TAKE / WITNESS / PICK on `\AA` / `\EE` (would bypass the rules) | "user error" / not proved |
| `B3_shadow_backends.tla` | backends with a shadowing `NEW VARIABLE` (4 false theorems, PTL, Zenon/Isabelle, SMT) | not proved |
| `B4_enabledwrapper_def.tla` + `ME.tla` | `BY DEF EnabledWrapper` to turn a lambdified ENABLED into the FALSE of `TLAPS.tla` | not proved (audit and upstream binaries) |
| `C1_blowup.tla` | exponential unfolding | refused after 5 s (D1) |

### 2.3 Mutation fuzzing of the matching [RUN]

`fuzz/gen.py` generates a random temporal formula `F(h)` (state functions with tuples, sets, IF, CASE with and without OTHER, function constructors with one or two bounds, EXCEPT with one or two path components or fields, records, `[S -> T]`, record sets, products, bounded and unbounded CHOOSE, set comprehensions with one or two bounds, quantifiers with one bound, two bounds with one domain, two bounds with two domains, no domain; ENABLED, primes, UNCHANGED, `[A]_v`, `<<A>>_v`, `\cdot`; `[]`, `<>`, `~>`, `[][A]_v`, `<><<A>>_v`, WF, SF, `\EE`, `\AA`, Boolean connectives) and one mutant `F'` that differs by one leaf, one operator, one argument swap, one swap of two bound variables or one dropped domain. Each formula is printed in two independent presentations: global definitions that abstract the bound variables (parameters shuffled), LET with parameters, `Ap1(LAMBDA a : ..., v)`, reversed equations, renamed bound variables, and (option) bound variables and eigenvariables named like the module variables `x`, `y`, `z`, the module variable being then reached through a definition. Three shapes: EEElim (S OMITTED about one formula, `\EE` about the other, both directions), AAElim (instance), EEIntro (variable witness). An own canonical form predicts the verdict.

| Batch | Cases | Controls accepted | Mutants refused | Mutants accepted |
|---|---|---|---|---|
| F1–F5 (no shadowing) | 615 | 249 | 366 | 0 |
| H21–H24 (shadowing 0.4) | 602 | 233 | 369 | 0 |
| J31, J41–J44 (more constructs, shadowing 0.3 / 0) | 732 | 292 | 440 | 0 |
| total | 1949 | 774 | 1175 | 0 |
| F2, F3 with `--parser sany` | 301 | 122 | 179 | 0 |

No control was refused with the final generator (the 19 refusals of a first run were a bug of my generator: a variable bound inside the abstracted subterm was passed as an argument). J44 is rejected by SANY because some mutants are not level-correct (swapped action and subscript); the default parser accepts them and the checker refuses them.
The S lemmas of these modules are OMITTED on purpose and are NOT valid in general: the modules test the matching, they are not false theorems.

## 3. Not covered

- The provenance tag and INV (which facts are `derived`, laundering through cited expressions, `Ob_support` + `trivial`/`E_eq`), the wiring in `prep.ml` beyond what is quoted here: other lens.
- `slevel` / `si` / `wf` / `safepos` as decision procedures (which formulas they accept), EnabledWrapper (W2), STATE/ACTION parameters (W5): other lens. I only read them where matching depends on them.
- Semantic soundness of R-HIST, R-CLOCK, R-PROPH beyond their matching code.
- Time flags: I read `compute_time`, `check_time_change`, `gen_step Use` and convinced myself that the checker's pointwise reading does not depend on them [ARG]; I ran no new time attack (the two existing `tquant_time_now_body*` tests are the only ones).
- Parametrised INSTANCE, subexpression references (`!`), labels, fingerprints: out of scope or refused by `unfold`.
- EXTENDS with LOCAL definitions of the same name; RECURSIVE (refused by construction); `-+->`.
- The SANY path was exercised only by re-running modules (A3, A5, A6, K1, K2, F2, F3); modules with shadowing cannot be parsed by SANY.
- Upstream, noticed in passing and not investigated: with `--parser sany`, `\A <<a, b>> \in S : P` aborts tlapm (`e_subst.ml` line 100, assertion); the default frontend does not check the arity of operator arguments (basis of U1).

## 4. Files

`/home/user/ee-work/redteam/unfold-match/`: `run.sh` (runner: prints the rule obligations and the failed ones), `A1`–`A6`, `B1`–`B7`, `C1`, `K1`, `K2`, `P1_at_except.tla`, `M.tla`, `ME.tla`, `EEElim_test.tla` (copy of the fast test, used to check the runner), `fuzz/gen.py` (`gen.py SEED N NAME [SHADOW]`), `fuzz/check.py` (`check.py NAME [--parser sany]`), `fuzz/*.tla` + `*.expect` (generated modules and predicted verdicts), `fuzz/batch2.log`, `batch2b.log`, `batch3.log`.
