# Fix 3b — ENABLED and \cdot of instantiated modules: report

Worktree `/home/user/wt/fix3b`, branch `ee/fix3b-enabled`, base 7251840d. Not pushed.
Tags: [RUN] observed; [READ] from the code; [ARG] hand argument.
Binaries (under `/home/user/ee-work/`): `run-int` = base 7251840d; `run-main` = unmodified upstream; `run-fix3b` = HEAD.
Command for a module: `<binary>/tlapm --cleanfp --toolbox 0 0 [--parser sany] File.tla`.
"Proved before" means: all obligations proved by `run-int`.

## 0. Result

The nine false theorems of the red-team report (C01, C03, C04, H01, H02, H03, B01, B02, Z02) are no longer proved, with either parser [RUN, section 7].
F1, F2, F3 are fixed by the translation that is right, not by a refusal. F4 is a refusal (error message, exit code 3).
Four more false theorems were found on the way and are closed. Three are proved by unmodified upstream; N4 is one that my own first commit made provable.

| | False theorem | Cause | `run-main` |
|---|---|---|---|
| N1 | `F(ENABLED A) <=> A` for a hidden action `A` and `F(u) == u`, by `ExpandENABLED`; with it `x = 0 => x' = 1` | the arguments of an application outside the scope of ENABLED were not visited by `auto_expansion_of_defs` | proved, both parsers [RUN] |
| N2 | `ENABLED (y' = 5 /\ z' = 5 /\ \E i \in {1} : ENABLED (y' = i /\ i # 5)) <=> FALSE` | `shift_indices_after_lambdify` composed two substitutions in the wrong order | proved, both parsers [RUN] |
| N3 | `I!F <=> (y = 0)` for `F == ENABLED (En' /\ x' = 1)`, `En == ENABLED (x' # x /\ x = 0)`, both in the instantiated module | F2 without a nested INSTANCE | proved, both parsers [RUN] |
| N4 | `Op(I!D) = Op(LAMBDA u : u = 1)` with `Op(F(_)) == F(y')`, hence `y' = 1` | replacement of an instantiated ENABLED by a quantifier around a LAMBDA parameter | module refused (failed assertion) |

In one sentence: the internal form `$EnabledWrapper(LAMBDA v : B)` now MEANS `\E v : ENABLED B`, and `$CdotWrapper(LAMBDA v : <<B1, B2>>)` means `\E v : B1 \cdot B2`; what produces the form, what moves it into the scope of another ENABLED, and what reads it all follow this meaning, and the form is read as `\E v : B` only where that is the same formula.

Section 9 says what is not verified and what I saw and did not pursue.

## 1. Commits (base 7251840d)

```
1a7850a5 Test ENABLED and \cdot of an instance with hidden parameters and nested scopes
31a69b46 Test ENABLED in an argument of an operator that is not expanded
10e37e0b Refuse a subexpression name that leads into an instantiated ENABLED or \cdot
1017e7da An operator is not substitutive in what an instantiated ENABLED or \cdot binds
28082c7b Test a definition with ENABLED primed inside ENABLED in an instantiated module
81faec0b Give the instantiated ENABLED and \cdot the meaning of the operators
e34043ed Do not refuse an instance whose parameter replaces a primed constant
c2547534 Positive tests for ENABLED and \cdot of instantiated modules
7d9fe03e Change the magic number of fingerprint files
2d1e8011 Test a quantifier between nested ENABLED, and a hidden parameter in WF
f5d1fc11 Fix the indices of variables bound between nested ENABLED, and two cases of instantiated ENABLED
affdef19 Tests for operators of an instance passed to second-order operators
a7a59200 Do not replace an instantiated ENABLED by a quantifier around a parameter of a LAMBDA
```

Every commit builds (`dune build src/tlapm.exe`) [RUN for the last one of each group; READ for the test-only commits].
Tests come before the code that makes them pass, except `instance_fairness_hidden_parameter_stest` and `instance_enabled_second_order_stest`, which I wrote after 81faec0b; both are proved by `run-int` [RUN].

## 2. The exact condition, and why the code enforces it

### 2.1 What the substituted formula is

Specifying Systems 17.8: for `I == INSTANCE M WITH x <- e`, `I!D` is the body of `D` in which `ENABLED A` is first rewritten so that the primed occurrences of the variables of `M` become occurrences of fresh variables `x$`, and then the substitution is applied to what is left (the unprimed occurrences). For `A \cdot B` the fresh variables stand for the primed occurrences in `A` and the unprimed ones in `B`. A definition with parameters is a macro: `I!D(arg)` is this rewritten body with `arg` for the parameter, and the ENABLED of the body binds the primed variables of `arg` as it binds everything else.

Two consequences that the old code missed, both [ARG] and both visible in tests:

- `I!D(arg)`, written in the instantiating module, is NOT the instance of `D(x)`. With `D(p) == ENABLED (x' = 0 /\ p' = 1)`: `D(x)` is `ENABLED (x' = 0 /\ x' = 1)`, FALSE, and so is its instance; `I!D(y)` is `ENABLED (x$' = 0 /\ y' = 1)`, TRUE, because `x$` is not `y`.
- A subexpression that is not a variable of `M` keeps its place: `(p)'`, `c'` for a constant `c` that a parametrized INSTANCE replaces by a parameter, `K'` for a definition `K == c`.

### 2.2 The form and its meaning

    $EnabledWrapper(LAMBDA v1..vn : B)          ==   \E v1..vn : ENABLED B
    $CdotWrapper(LAMBDA v1..vn : <<B1, B2>>)    ==   \E v1..vn : B1 \cdot B2

(documented at the head of the new section of `src/expr/e_action.ml`). The parameters are constants. The body of the \cdot form is now a pair: with a conjunction one cannot tell in which argument a subexpression stands, and so in which state it is evaluated.

The form denotes the substituted formula of 2.1 if and only if these four conditions hold. Each was violated by one finding.

**C-bind.** In `B`, exactly the occurrences of variables of `M` that the operator binds are parameters; every other subexpression is where the module has it, with its prime. Then substituting into `B` is substituting into the rewritten body of 2.1, and the meaning above is ENABLED of it.
*Was violated by:* F1 (`S(p)'` became `S(p)`: every prime inside ENABLED was dropped), F3 (`c'` became `c`; an unprimed `c` in the second argument of \cdot was conjoined with the first argument).
*Enforced by:* `lambdify_action_operators#expr`, case `Prime`, with the new method `rigid`: the prime is omitted only if the expression under it has the same value in all states under every later substitution and application — after the variables have become parameters, it mentions only bound constants (and, in a proof obligation, declared constants and constant-level definitions). In a module that is being instantiated, a constant of the module, a definition, and a parameter of the definition keep their prime. [READ]

**C-expand.** No subexpression of `B` that is left unexpanded hides an occurrence that the operator must bind. A definition is left as a reference only if (a) its level is below the bound of its position (the old rule), and (b) no argument exceeds the position at which the operator itself evaluates the corresponding parameter (new: `param_positions`, three values `Free`, `Cur`, `Bnd`), and (c) no argument is an operator that binds one of its own parameters. Otherwise it is expanded, and to its ORIGINAL body.
*Was violated by:* N3 and H01 (the expansion gave the already rewritten body of an earlier definition of the same module, whose parameters nothing relates to the variables of the unit being rewritten), the theorem variant of F1 (`TM == D(w)` stayed `I!D(z)`; see 2.1).
*Enforced by:* `auto_expansion_of_defs#arguments_need_expansion`; `Module.Elab.lambdify_enabled_cdot` now keeps the units as written in the context that later units see, so `expand_definition` gives the original body. [READ]

**C-scope.** A form inside the scope of another ENABLED or \cdot is evaluated in the states that the outer operator binds.
*Was violated by:* F2 (the form was returned unchanged whatever the scope).
*Enforced by:* both passes now visit the body of a form with the scope they are in (`auto_expansion_of_defs#wrapper_body`, the first case of `lambdify_action_operators#expr`). This is right only for a form whose parts are evaluated where the form is ("settled" during instantiation, `settled_visitor`; "clean" in an obligation). A form that is not is first written with the operator itself, `wrapper_to_operator`, and then handled like any ENABLED. [READ]

**C-read.** Whoever reads the form as `\E v : B` (the back-ends, which treat it as an uninterpreted operator that depends on the values of the free identifiers of `B`; `replace_action_operators_with_quantifiers`) may do so only if `B` is a state-level expression (for \cdot: `B1` state-level and every nonconstant part of `B2` under a prime), and the free identifiers of `B` cannot be given nonconstant values afterwards.
*Was violated by:* F1 in the instantiating module (`I!D(z')` after DEF: body with `z'`), F3, N4.
*Enforced by:* `Expr.Action.normalize_wrappers`, called by `Backend.Prep.normalize_expand` on every obligation after the DEF expansions and again by `auto_expansion_of_defs#wrapper` on every form that an automatic expansion exposes: primes of constants are removed from the body, and a form that is still not clean becomes `\E v : ENABLED B` with the operator `ENABLED` itself (`\E v : B1 \cdot B2`). For N4: `check_wrapper_parameters` (a LAMBDA parameter in the body of a form that is about to be replaced by a quantifier is the same error as under ENABLED). An operator is no longer substitutive in a parameter that occurs in a form (`compute_substitutivity_array`), so a hidden `I!D(z')` is coalesced as a whole, like `D(z')`. [READ]

Argument that the four conditions suffice [ARG]. By induction on the nesting of instances and of the operators. (1) When a unit of `M` is rewritten, C-expand makes every occurrence of a variable of `M` that an ENABLED of the unit must bind syntactically visible inside that ENABLED: either it is written there, or it comes from a definition that is expanded (level rule, or argument rule), or from an inner form that is settled, whose variables at current-state positions are renamed by C-scope. (2) C-bind then gives a body that differs from the rewritten body of 2.1 only by the names of the fresh variables, which are the LAMBDA parameters. (3) The substitution of INSTANCE and the application to arguments are plain substitutions into this body; the meaning `\E v : ENABLED B` commutes with them because the parameters are rigid and cannot be captured (de Bruijn indices; names are normalized against the identifiers in use). (4) The only steps that use more than the meaning are those of C-read, and they check their condition on the final formula.

What the argument does NOT cover: see section 9, points 1–4.

### 2.3 Refusals introduced, and what became possible

Refusals (each an error message and a failed obligation or an abort, never "proved"):

- F4: a subexpression name (label or positional selector) that leads into the argument of an instantiated ENABLED or \cdot: abort with exit code 3 [RUN]. Why not the right translation: the name denotes the argument with the substitution applied, the form has LAMBDA parameters instead of primed variables, and nothing records which substituted expression each parameter stands for. With SANY the name is resolved by SANY; it fails to convert an instantiated subexpression that mentions ENABLED (existing behavior).
- A parameter of a LAMBDA in the scope of ENABLED or \cdot, or in the body of a form that is expanded, in a proof obligation: the obligation fails with "Declared operator `u` has unknown level ...". Before: failed assertion for a direct occurrence (abort), nothing at all for a hidden one [RUN, `sib/Lam.tla`]. Why not the right translation: the quantifier form is right for constant arguments only, and the operator that takes the LAMBDA can supply any argument; expanding that operator is the way out, and the message says so.
- N1: `F(ENABLED A)` with `A` hidden and `ExpandENABLED` now fails with "Hidden definition of operator `A` needs expansion" [RUN]. This is the existing rule, applied where it was skipped.

Became possible (was a failed assertion at INSTANCE, `e_action.ml` line 370, for every module with an operator parameter written under ENABLED, WF or SF) [RUN, tests of section 5]:

- `Fair(i) == WF_x(x' = i)`, `En(i) == ENABLED <<A(i)>>_v`, `D(p) == ENABLED (... p ...)` in an instantiated module, applied to constants, state functions, and (where the levels allow) actions.
- A parametrized instance `I(a) == INSTANCE M WITH c <- a` of a module that primes `c` inside ENABLED (was refused by `primed_parametric_constant`, TLAPM parser).
- The valid `ENABLED ((I0!En)')`.

## 3. The items

### F1 — a parameter hidden in an argument of an unexpanded operator

Root cause, verified [RUN `run-int` on the reproducers, READ]: as in the red-team report. `auto_expansion_of_defs#expr` returned an application of level below the bound without visiting its arguments; the level of `S(p)` is 0 because a parameter counts as a constant; `lambdify_action_operators#expr` then dropped every prime inside the scope. Two further facts that the report does not have:
- the imported theorem is wrong too, independently of any DEF: `I!TM` for `TM == D(w)` was the application `I!D(z)`, and with `x <- y, w <- y` the instances of `D(x)` (FALSE) and `D(w)` (TRUE) were the same expression (`instance_enabled_hidden_parameter_theorem_stest`, proved before);
- with the parameter written directly, the module could not be instantiated at all (failed assertion), so the hidden form was the only one that got through.

Change: `src/expr/e_action.ml`: `auto_expansion_of_defs` (arguments visited; `arguments_need_expansion`; parameters of unknown level allowed during instantiation, an error message in obligations), `lambdify_action_operators` (`rigid`), the new section "The forms of ENABLED and \cdot that module instantiation produces" (`wrapper_of`, `position_visitor`, `param_positions`, `settled_visitor`, `wrapper_normalizer`, `normalize_wrappers`); `src/backend/prep.ml` (`normalize_wrappers` in `normalize_expand`); `src/module/m_elab.ml` (`lambdify_expr` passes `~instantiation:true`; `lambdify_enabled_cdot` keeps the original units in the context); `src/expr/e_substitutive.ml` (case for the forms); `src/expr/e_levels.ml` (the level of the ENABLED form is 1 whatever is in its body).
Choice: right translation. The definition is accepted with its parameter; the application is right for every argument (C-bind, C-read).

### F2 — a form under a prime inside ENABLED, or in the second argument of \cdot

Root cause, verified [RUN, READ]: the two shortcuts named in the report. In addition N3: no nested INSTANCE is needed, because the context in which a unit of the instantiated module was rewritten held the REWRITTEN earlier definitions, so `En'` inside `ENABLED` expanded to a form.
Change: `e_action.ml` (both passes visit the body of a form; `wrapper_settled` / `wrapper_to_operator` before that); `m_elab.ml` (`lambdify_enabled_cdot`).
Choice: right translation (C-scope). `ENABLED ((I0!En)')` is proved [RUN, `INSTANCE_nested_scope_test`].

### F3 — `primed_parametric_constant`

Root cause, verified [RUN on B01, B02; READ]: as in the report; the check is syntactic and incomplete by construction.
Change: `m_elab.ml`: `primed_parametric_constant`, `depends_on_parameter` and the type `prime_scope` are REMOVED, with the error "Cannot instantiate module ... a parameter is substituted for the constant". C-bind makes the translation right for a constant in any position, so `J(y)!D` is the formula obtained by substitution, which is what the false theorems contradicted.
Choice: right translation instead of a larger refusal. Why: a complete syntactic check would have to refuse every constant that is an argument of an operator inside ENABLED, which is most parametrized instances of modules with fairness. Consequence to know: with the TLAPM parser `J(y)!D` for a variable `y` is accepted (SANY rejects it) and means `ENABLED (y' # y)`; the level of the argument of a parametrized instance is still not checked anywhere (open item of fix1b, unchanged).
Test whose outcome changed: `instance_parameter_enabled_test` (expected the refusal) is now `instance_parameter_enabled_stest` (expects `~I(x)!D` to fail).

### F4 — a label inside an instantiated ENABLED

Root cause, verified [RUN Z02, READ]: `find_label` and `deref_num` walk into the LAMBDA of the form.
Change: `src/expr/e_deref.ml`: `is_instantiated_action_operator`, `instantiated_action_operator_error`; `find_label` raises the error when the label is found inside a form, `deref_num` when the selector is applied to a form. Naming the form itself (`I!Nx!2` for a disjunct that is an ENABLED) still works [READ; not tested].
Choice: refusal, see 2.3.

### N1 — ENABLED in an argument of an operator, outside any scope

`auto_expansion_of_defs#expr`, case `Apply (Ix n, _) | Ix n` with `level = None`, returned `e` [READ]. `lambdify_action_operators` does visit the arguments, so the ENABLED was rewritten without the expansion of the definitions inside it: `F(ENABLED A)` became `F(\E r_0 : A)` [RUN, `--debug=backends`]. Fixed by visiting the arguments (`visit_arguments`).

### N2 — a binder between two nested ENABLED

`shift_indices_after_lambdify` computed `Subst.compose s (Subst.shift n)`, which applies the shift first. For an index bound between two LAMBDAs, `s` is the identity on the index but not on the index plus `n`, so the identifier was shifted past the outer LAMBDA: `i` became `y_1` [RUN, obligation printed in the test header]. Now `Subst.compose (Subst.shift n) s`. Without a binder between the LAMBDAs both orders agree, which is why the existing tests passed. The unused classes `expansion_of_action_operators` / `shift_indices` have the same order and are unchanged (dead code).
I found it because the conversion of a form to `\E v : ENABLED B` puts a quantifier between two ENABLED; the battery (section 6) flagged `I1(z)!G8(z)`.

### N4 — my regression, found by my own review, not by a test

After 81faec0b a clean form whose body mentions a parameter of an enclosing LAMBDA was replaced by a quantifier. `Op(LAMBDA u : I!D(u))` with `Op` hidden became `Op(LAMBDA u : \E x_1 : x_1 = 0 /\ u = 1)`, equal to `Op(LAMBDA u : u = 1)` for a back-end, while `Op(I!D)` is `I!D(y')`. `y' = 1` was proved from three theorems [RUN at f5d1fc11, `sib/Ho.tla`]. Closed by `check_wrapper_parameters` and `new_scope`; `instance_enabled_lambda_parameter_stest`.
The battery of section 6 would not have found it (no shape with a second-order operator that is left hidden). I state this because it shows the limit of the battery.

## 4. Sibling paths

| Path | Verdict | Evidence |
|---|---|---|
| WF / SF with a hidden parameter | affected (the ENABLED formula of `WF_x(x' = S(p)')` was read as `z # y`), fixed | `instance_fairness_hidden_parameter_stest` (proved before, fails now) [RUN]; `Fair(i)` in `INSTANCE_operator_parameter_test` |
| `UNCHANGED`, `[A]_v`, `<<A>>_v` with the parameter | affected, fixed | battery `Bat`, templates `unch`, `box`, `ang`; `Bat2` shapes 12–14 [RUN] |
| LET definition holding the parameter | affected, fixed | battery slot `let`; red-team control C02 said LET was refused: that held only for a LET whose level made it expand |
| LAMBDA arguments, second-order operators | affected, fixed for defined operators; refused in obligations when the operator stays hidden (2.3) | battery slot `ap`; `INSTANCE_second_order_test`, `instance_enabled_second_order_stest` (proved before), `instance_enabled_lambda_parameter_stest` [RUN] |
| recursive operators | not affected: the proof manager stops with `Failure("Expr.Anon: Recursive")` on any module that uses one inside ENABLED, before and after | `p/Rec.tla` [RUN, both binaries, both parsers] |
| CHOOSE, set constructor, quantifier binders in the scope | affected through N2 only when a second ENABLED is nested inside the binder; fixed | battery templates `cho`, `chop`, `setc`, `quant`; `Bat2` shapes 15–17, 21; `enabled_nested_binder_stest` |
| ENABLED inside the first argument of \cdot | not affected by itself (current-state position); covered | battery templates `encd1`, `encd2`, `cden` |
| three levels of INSTANCE | affected (same as H01), fixed | `Bat2`, placements `I2!I1`, `I2!H`, `I2!HP` |
| parametrized instance inside a parametrized instance | affected (F3 at depth 2), fixed | `BatP`, `BatPS` |
| the SANY path | same code: SANY converts `INSTANCE` to an `Instance` definition and `Module.Elab.instantiate` does the rest [READ `src/sany/sany.ml`, `ModuleInstanceKind`]; all tests and the batteries run with both parsers | section 6, 7 |
| a definition of the SAME instantiated module primed inside ENABLED | affected (N3), fixed | `instance_enabled_primed_definition_stest` |
| ENABLED in an argument of an operator, no INSTANCE | affected (N1), fixed | `enabled_operator_argument_stest` |
| the rule checker for `\EE` (`e_tquant.ml`, not mine to edit) | not affected in the unsafe direction [READ]: `slevel_enabled_lambda` refuses a form whose body has level above 1, which is now exactly a form that is not clean. Its message and the unit test title "a prime that is left in the ENABLED wrapper is not bound by it" describe the old reading and are now inaccurate (the prime IS bound); the refusal itself is conservative under both readings. | 128 `ok` of `tquant_check_reasons.sh` |
| fingerprints | affected: the fingerprint is taken before the expansion, so a result stored for H02's `L1` by an older binary would be reused. Magic number changed (20261225). | commit 7d9fe03e; fix3a may change the same line |

## 5. Tests added

Soundness tests (`test/soundness_tests`, each proved by `run-int` with both parsers unless noted, each with exactly one failing obligation now [RUN]):

| Test | Finding |
|---|---|
| `instance_enabled_hidden_parameter_stest` | F1 / C04 |
| `instance_enabled_hidden_parameter_action_stest` | F1 / C01 |
| `instance_cdot_hidden_parameter_stest` | F1 / C03 |
| `instance_enabled_hidden_parameter_theorem_stest` | F1, imported definitions `E == D(x)`, `F == D(w)` |
| `instance_fairness_hidden_parameter_stest` | F1 in WF |
| `instance_enabled_second_order_stest` | F1 through a second-order operator |
| `instance_enabled_primed_stest`, `_small_stest`, `_nested_stest` (+ `InstEnA.tla`, `InstEnB.tla`) | F2 / H02, H03 K3, H01 |
| `instance_enabled_cdot_second_stest` | F2 / H03 K5 |
| `instance_enabled_primed_definition_stest` | N3 |
| `instance_parameter_operator_prime_stest`, `_lambda_prime_stest` | F3 / B02 (TLAPM parser; `sany-rejects:`) |
| `instance_parameter_cdot_stest`, `_enabled_cdot_stest` | F3 / B01 (TLAPM parser; `sany-rejects:`) |
| `instance_parameter_enabled_stest` | was `_test` (refusal expected); with `run-int` the instance is refused |
| `enabled_operator_argument_stest` | N1 |
| `enabled_nested_binder_stest` | N2 |
| `instance_enabled_lambda_parameter_stest` | N4 (proved at f5d1fc11 only) |
| `instance_enabled_label_test` (`parser: tlapm`, `result: 3`) | F4 |

Positive tests (`test/fast/enabled_cdot`, both parsers unless noted):

| Test | Obligations | Content |
|---|---|---|
| `INSTANCE_renaming_test` | 120 | `Ren.tla` / `RenM.tla` of the red team, in one file |
| `INSTANCE_operator_parameter_test` | 41 + 6 | parameters under a prime, in the current state, in the intermediate state of \cdot, in WF; constant, state and action arguments; applications inside the module; imported theorems |
| `INSTANCE_nested_scope_test` | 23 | `ENABLED ((I0!En)')` and seven neighbours, in the module, in the instantiated module, through two levels |
| `INSTANCE_parametrized_constant_test` | 14 | `I(k)!D` for constants `k` |
| `INSTANCE_parametrized_constant_state_test` (`parser: tlapm`) | 8 | `I(x)!D` for a variable: the substituted formula |
| `INSTANCE_second_order_test` | 12 + 2 | operators of the instance passed to second-order operators |

## 6. Differential battery

Directory `/home/user/ee-work/impl/fix3b-battery/` (generators `gen_bat.py`, `gen_bat2.py`, `gen_bat3.py`; runner `run_bat.py`, `retry.py`, `run_all.sh`; results `summary.txt`, `*.res`).
For each shape three theorems: A `Inst <=> Direct` (the instantiated definition against the formula written with the operators themselves; in `Direct` the variables that the instantiated operator binds are fresh variables, as in 17.8), B `Inst <=> Wrong` (`Wrong` is the old reading: the hidden argument or the inner instantiated operator is a constant read in the current state), C `Direct <=> Wrong` (control without instance).
An attack succeeds if A is not proved, or if B is proved and C is not. The theorems use `SMTT(4)`; the shapes that are not conclusive are run again with the default back-ends (`retry.py`).

Results [RUN at a7a59200; read by the orchestrator from `summary.txt`]. "Proved" columns are before the retry; every shape that was not conclusive was settled by the retry.

| Battery | Parser | Shapes | A proved | B proved | C proved | B proved and C not (attack) |
|---|---|---|---|---|---|---|
| Bat | default / SANY | 766 | 764 (766 after retry) | 392 | 392 | 0 |
| Bat2 | default / SANY | 162 | 154 (162 after retry) | 39 | 40 | 0 |
| BatC | default / SANY | 178 | 178 | 178 | 178 | 0 |
| BatCS | default | 315 | 315 | 122 | 122 | 0 |
| BatP | default / SANY | 19 | 19 | 19 | 19 | 0 |

`BatPS` ran with the default parser only; its result is in `summary.txt`.

Limits of the battery: A and B/C compare with the proof manager's own treatment of the direct formula, so an error common to both is invisible (N2 was such an error until a shape made the two sides differ). It has no shape with an operator that stays hidden around the instantiated one (N4).

## 7. Suites

The author of the branch was stopped before the final suites. They were run by the orchestrator, not on this branch alone but on the tree that merges fix3a and fix3b (13e7795b) [RUN]:

| Suite | Default parser | SANY |
|---|---|---|
| `test/fast` | 254/254 | 254/254 |
| `*_test.tla` of `test/soundness_tests` | 24/24 | 24/24 |
| `*_stest.tla` (one false theorem per file) | 428 cases, none proved except the one marked `known:` | same; 54 of them are rejected by SANY, as their `sany-rejects:` line says |
| `tquant_check_reasons.sh` | 136 `ok`, nothing else | - |

The nine modules of the red team: every one has failed obligations or is refused, with both parsers; `Ren` 120/120 with both parsers.

## 8. Experiments

Run by the orchestrator on the merged tree: see `notes/P3-P4-integration-log.md`.

## 9. Open, unverified, suspicious

This section was written by the orchestrator from the text above; the author was stopped before writing it.

1. The four conditions of 2.2 rest on a hand argument [ARG] and on the reading of the code by its author only. An independent review is round 3 of the red team (`redteam3/enabled-forms.md`).
2. The battery compares with the treatment of the direct formula by the same tool; an error common to both is invisible. It has no shape with an operator that stays hidden (N4).
3. The level of the argument of a parametrized instance is not checked by the default parser.
4. The message and a unit test title of `slevel_enabled_lambda` (`e_tquant.ml`) describe the old reading of the form.
