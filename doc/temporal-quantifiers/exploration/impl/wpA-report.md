# WP-A — atom identity in coalescing, opaque `\EE` atoms, nested sequents: report

Worktree `/home/user/wt/wpA`, branch `ee/wpA-atoms-sequents`, 7 commits on upstream main 342a7440. Not pushed.
"Base" is a binary built from 342a7440; "new" is the branch head. [RUN] = observed in this session; [ARG] = argued on paper, not machine-checked.

Commits (tests first, then fixes):

| Commit | Content |
|---|---|
| bf85e954 | 22 soundness tests (coalescing capture, argument order, nested sequents) |
| 1c2390c7 | 2 soundness tests (declarations of the same name: #387 part 2, PTL instance under ENABLED) |
| e412c109 | `coalesce.ml`/`.mli`: structural names, unique declaration names, first-order front-end (A1, A2, A4, A5); `known:` removed from the 8 #310 tests; 2 #309 tests now expect a proof |
| a6e027cb | `pltl.ml`: PTL names, polarity of nested sequents (A1, A2, A3); comment in `ls4.ml` |
| 6bc0c4c6 | 6 positive regression tests |
| c79e0e93 | `Unprimable` of a constant in names; test |
| 26c20a99 | 1 more soundness test (repeated declaration, PTL) |

Note on commit messages: each ends with `Co-Authored-By` / `Claude-Session` trailers. The work order said not to add co-author trailers; the
harness of this session requires them. Strip them before upstreaming if unwanted (upstream history itself carries such trailers).

## 0. Summary

| Item | Result | False theorem proved by base? [RUN] |
|---|---|---|
| A1 atom identity (#310 capture, #376 argument order) | fixed, both front-ends [corrected after review: not for `WF`/`SF` in the first-order front-end, which were not coalesced at all and reached Isabelle as first-order terms; fixed in the follow-up, sec. 7.2] | yes: 13 new tests, the 8 upstream `known` tests, and the #310/#376 `known` tests of PR 354 |
| A2 `\EE`/`\AA` as opaque atoms | PTL: kept, alpha-variants identified. First-order: outermost `Tquant` is an atom with constant parameters | yes for capture (6 tests with `\EE`); completeness otherwise |
| A2 `[]\AA` / `<>\EE` commutation | kept: valid and applied uniformly (sec. 1.5) | no |
| A3 nested sequents in PTL | fixed by polarity; instance by name kept where sound [corrected after review: the instance was still taken when the sequent uses a declared STATE/ACTION/TEMPORAL operator that may depend on the target; `may_refer_to` covered definitions only. Fixed in the follow-up, sec. 7.3] | yes: 4 tests |
| A4 nested `NEW VARIABLE` sequents in first-order back-ends | fixed: such a sequent becomes one atom when a coalesced formula in it depends on what it declares | yes: 1 test (SMT) |
| A4 name-keyed lookups, #387 part 2 | fixed by giving different names to different declarations | yes: 2 tests |
| A5 `vars_visitor` | removed (no longer needed) | n/a |

Suites [RUN], exact counts (final run on the branch head, logs in sec. 3):

| Suite | Base 342a7440 | New |
|---|---|---|
| soundness | 149 run, 149 pass (10 carry `known:`) | 174 run, 174 pass (2 carry `known:`) |
| fast | 170 / 170 | 176 / 176 |

## 1. Changes and soundness arguments

### 1.1 Names of coalesced expressions — `src/frontend/coalesce.ml`
Removed: `crypthash` (digest of the printed expression), `coalesce_operator` (function), `coalesce_apply` (unused), `int_compr`, `IxSet`,
`vars_visitor`, `compute_vars`.
Added: type `key` and `new_key`, `key_name`, `add`, `add_string`, `add_hole`, `add_unique`, `add_expr`, `add_declared`, `add_defn`, `add_hyp`.

A coalesced expression e in context cx is replaced by `Opaque name` or `Apply (Opaque name, args)`. `name` = `"h"` + base32(MD5(key))
(27 characters, LS4 limit is 31; same format as PR 339). `key` is a serialisation of e (`add_expr`):
* every constructor is written as `(tag child ...)`; strings (field names, numbers, `Opaque`, identity names) are prefixed by their length. The
  encoding is prefix-free, hence injective on what it writes [ARG];
* a variable bound inside e (by `\A`, `\E`, `\EE`, `\AA`, CHOOSE, set constructors, functions, LAMBDA, LET, a nested sequent) is written
  as its de Bruijn index `(b n)`; binder names are not written. So alpha-equivalent expressions have equal keys, and a bound variable can never
  be confused with a declaration of the context (#310);
* a free occurrence of a declaration of the context is written by `add_declared`:
  * `Fresh (_, _, Constant, _)`, with or without parameters: a **hole** `(_)`; the occurrence (`Ix`) is appended to `args`. Every occurrence makes
    its own hole (no sharing), in the order of the traversal. Name and argument list come from the same traversal, so they cannot
    disagree (#376);
  * anything else (`Flex`, `Fresh` of kind State/Action/Temporal/Unknown, `Defn`): **identity**, `(kind len:name)` with the name of the
    declaration, and the position of the declaration is recorded in `key.deps`;
* `closed = true` (PTL): no holes, constants are identity too;
* ignored because they do not change the meaning: `Parens` (and labels), `With`, the Boolean of `Box`, `Unprimable` around a constant-level
  expression (commit c79e0e93);
* not serialised: `Bang` and the tuply binders (they do not reach the front-ends: the generic visitors used before fail on them). They get a
  key that is unique per occurrence (`add_unique`), which is sound and incomplete.

Soundness argument [ARG]. Fix a behavior s and a position in it. Interpret the symbol with key K and n holes as the function that maps
values (and constant operators) d1..dn to the meaning, at s, of the expression described by K with the i-th hole denoting di. This is
well defined because (i) K determines the expression up to renaming of bound variables and up to the choice of what fills the holes,
(ii) the identity names in K determine the declarations: different declarations of one obligation have different names (1.2),
(iii) what fills a hole is rigid: a constant has the same value in all states, a constant operator is the same function on values in all
states, so the meaning of an arbitrary TLA+ expression (including `[]`, `ENABLED`, `\EE`) is a function of these values.
Under this interpretation every replaced occurrence has the meaning of the expression it replaces. Hence if the coalesced obligation is
valid in first-order logic (for all interpretations of the symbols), the original one holds at s.
Flexible variables and declared STATE/ACTION/TEMPORAL operators are never holes: the meaning of `[](x = 1)` is not a function of the current
value of x, and with x as an argument `x = y` would give `[](x = 1) <=> [](y = 1)` (guard tests `coalesce_flex_equality_*`).

Deviation from the work order: it suggested that *operator-shaped constants* be identity. They are holes (rigid second-order parameters).
Reasons: the argument (iii) covers them; base passed them as arguments too; with identity, `fresh_op_modality_test` (a lemma
`ASSUME NEW R(_, _) PROVE ENABLED R(x, x) <=> R(x, x)` used by Isabelle) and `operator_valued_expr_smt_test` (expects the SMT type-synthesis
refusal of an operator-valued argument) fail [RUN]. SMT refuses an operator-valued argument of a coalesced symbol, so the second-order
flattening of `n_flatten.ml` (#387 part 1) is not reached through these arguments [RUN on that test].

### 1.2 Different names for different declarations — `unique_name`, `set_hyp_name`, `unique_hyp_name`
Both front-ends rename every `Fresh`, `Flex`, `Defn(Operator|Recursive)` hypothesis of every sequent of the obligation so that no two have the
same name (`VARIABLE_x_`, `VARIABLE_x_1`, ...; names produced by `rename_with_loc` end with `_`, variants with a digit, and a table of used
names decides). Pragma definitions keep their name (back-ends find them by name).
This is what makes a name an identity in keys. It also makes sound, without touching them, the name-keyed mechanisms downstream [ARG]:
`coalesce_primed_var` (`name#prime`), `Encode.Rewrite.elim_flex` (`name_prime` looked up by name), the Zenon/Isabelle printers, and
`n_flatten.ml` `compare_expr`/`same_app`, which compare non-local variables by hypothesis name (#387 part 2: test
`issue387_repeated_declaration_smt_stest`, proved FALSE on base, also accepted by SANY in this build).
Binders inside expressions are not renamed: they are de Bruijn indices in keys, and the printers already rename them (`Ctx`).

### 1.3 First-order front-end — class `coalesce_modal_visitor`, `coalesce_modal`
`frontend/action.ml` is unchanged. In `coalesce.ml`:
* `coalesce` (method): key of e, symbol applied to the holes. Used for `[]`, `<>`, `~>`, `ENABLED`, `\cdot`, `UNCHANGED`, a primed
  non-variable (as before) and now for **`Tquant`** (A2). The traversal does not enter a coalesced expression, so the outermost `\EE`/`\AA` is
  the atom and no back-end sees a `Tquant`, let alone as `\E`.
* `coalesce_operator` (method): application of a non-Leibniz operator. The key is the application with a hole at each argument that is
  constant-level or at a Leibniz position (the argument, coalesced recursively, is passed), and with the other arguments serialised in the key
  (their constants are holes). Before, the name was the printed application and *all* arguments were passed. This fixes the three PR 354
  tests "Coalescing a declared STATE/ACTION/TEMPORAL operator drops the quantified argument". The star criterion (`get_level = 0` or
  `get_substitutive_arg`) is unchanged and trusted (E_levels, E_substitutive are not in this package).
* `deps` / `binder`: the positions of the declarations that are part of the identity of the symbols created so far. A symbol whose identity
  contains a variable that is *bound in the obligation* is wrong inside the scope of that binder: the symbol is one fixed proposition, the
  formula depends on the bound variable. When the traversal leaves a binding construct with such a dependency:
  * nested **sequent** or `Quant` (or CHOOSE, set constructors, function, LET): the whole construct is coalesced (its bound variables become
    de Bruijn indices of one key);
  * `Lambda`: a LAMBDA is an operator, not a value, so `Cannot_coalesce` is raised and caught at the enclosing application, which is
    coalesced as a whole (`G(LAMBDA a : <<a', b'>>)` becomes one symbol). Last resorts, not reached in any test: a top-level fact is replaced by
    TRUE with a warning, a goal makes the obligation `FALSE` with a warning.
  A primed occurrence `s'` of a non-`Flex` declaration (`STATE s`, LAMBDA parameter) counts as such a dependency; for `Flex` the back-ends
  bind `x'` together with `x`.
* A4: consequently a fact `ASSUME NEW VARIABLE x, [](x = 1) PROVE x' = 1` is one opaque proposition for SMT, Zenon, Isabelle, instead of
  `\A x, x' : h(x) => x' = 1`. A nested sequent binding a variable is still read first-order when no coalesced formula in it depends on the
  variable (test `nested_sequent_flex_action_test`). Argument for the remaining reading [ARG]: the fact holds for all behaviors of x,
  every pair (value now, value next) is realised by some behavior that agrees with s on everything else, and the other symbols of the
  sequent do not depend on x; so `\A x, x'` over values is implied.
  In goal position such a sequent is an atom, so the obligation is not provable unless the same sequent (up to alpha) is a fact.
* A5: `vars_visitor` is gone; sequents inside expressions are handled by `add_hyp` (keys) and by the generic visitor.

### 1.4 PTL — `src/frontend/pltl.ml`, `coalesce_fol`; `Coalesce.coalesce`, `Coalesce.may_refer_to`
* Every maximal non-propositional subformula becomes `Opaque name` with the closed key. `canonicalize_lambda_names` is removed (de Bruijn keys
  subsume it; `Fairness_INSTANCE_test` still passes [RUN]). `\EE h : F(h)` and `\EE k : F(k)` are the same atom.
* A3. LS4 prints a sequent as an implication and prints no declaration. The front-end now tracks polarity (`Pos`/`Neg`/`Mixed` through
  `~`, `=>`, `<=>`, `/\`, `\/`, `[]`, `<>`, `'`, sequents):
  * a sequent whose hypotheses are all visible facts: implication, as before (no quantifier is lost);
  * a sequent with declarations at negative polarity (a usable fact, also under `[]`): kept, i.e. LS4 sees an *instance*, which is a weaker
    fact. The instance is chosen by naming: a declaration takes the name of the declaration of the same source name, kind and shape that is in
    scope where the sequent stands, otherwise a new unique name (instance at a fresh symbol). A constant (of any shape) may take any such
    target. A non-constant declaration (variable, STATE/ACTION/TEMPORAL operator) takes the target only if the target does not occur in the
    sequent, the sequent uses no non-constant definition (`may_refer_to`), and the target is not used twice in the sequent
    [corrected after review: a declared STATE/ACTION/TEMPORAL operator used in the sequent was not checked, see sec. 7.3];
  * any other sequent with declarations or hidden facts (assumption of a fact, under `<=>`, goal): one atom for the whole sequent.
* Argument [ARG]. Atom = meaning of the abstracted formula at each suffix: any formula qualifies; equal keys, equal meanings (1.1).
  Instance at negative polarity: `\A c : P(c) => Q(c)` implies its instance at any constant; replacing a hypothesis by a weaker one is sound.
  For a non-constant declaration the instance must be the *semantic* substitution; the syntactic renaming x := T equals it when the
  renaming is injective on the free variables of the sequent. Otherwise it is not: `ASSUME NEW VARIABLE z PROVE ENABLED (z' # Z')` with
  `Z == z` (the module's z) is valid, its renaming is `ENABLED (z' # z')` (test `nested_sequent_instance_enabled_ptl_stest`, proved on base).
  The check does not read bodies of hidden definitions (only their level): a stored result is found by a fingerprint that does not contain
  these bodies, so the decision must not depend on them.
  At positive polarity the instance would weaken an assumption of a fact, i.e. strengthen the fact: unsound (F1, F3, g01); the atom is exact.
* `src/backend/ls4.ml`: a comment only. The printer still drops declarations; the only producer of its input is `Pltl.process_obligation`.

### 1.5 `[]\AA` and `<>\EE` commutation (`action.ml`, `box_commuter`, `dia_commuter`) — kept, unchanged
* Valid under the stuttering-closed semantics [ARG]: s |= `\EE x : F` iff there are r, t with r stuttering-equivalent to s, t equal to r
  except for x, t |= F. `<>\EE x : F => \EE x : <>F`: take the witness (r, t) for the suffix s^n and put the first n states of s in front
  of both. `\EE x : <>F => <>\EE x : F`: if t^m |= F, then r^m is stuttering-equivalent to some suffix s^n, and (r^m, t^m) is a witness for it.
  No assumption on F. The `[]`/`\AA` case is the dual.
* Uniform: `symbol_commute` is a pre-pass over the whole obligation (facts, goal, nested sequents, quantifier bodies), so two occurrences of
  one formula are rewritten alike before names are computed. An occurrence below another modal operator is not rewritten, but then it is
  inside a larger atom. With them `[](\AA x : F)` and a user-written `\AA x : []F` are the same atom (C1 `BoxAA.tla`, now proved by SMT [RUN]).
* PTL does not commute; it keeps `[]` outside the atom.

## 2. Tests

### 2.1 New soundness tests (`test/soundness_tests/`), one false theorem each, lemmas `OMITTED`
"base" = the false theorem is proved by base [RUN]; all fail to prove with new [RUN].

| Test | Source | base |
|---|---|---|
| `coalesce_capture_exists_ptl` | H1 / B1 | proved |
| `coalesce_capture_forall_box_{smt,zenon}` | B6 | proved |
| `coalesce_capture_box_exists_{smt,zenon,ptl}` | R3, H5 | proved |
| `coalesce_capture_tquant_ptl` | d02b (`\EE`, natural names) | proved |
| `coalesce_capture_tquant_flex_ptl` | H4 | proved |
| `coalesce_capture_box_tquant_{smt,zenon,isa,ptl}` | d03b | proved |
| `coalesce_arg_order` | #376, adapted from PR 354 `issue376_arg_order_stest` | proved |
| `coalesce_flex_equality_{smt,zenon,isa,ptl}` | `x = y, [](x = 1) |- [](y = 1)` | not proved (guards) |
| `nested_sequent_flex_modal_smt` | N2 | proved |
| `nested_sequent_flex_modal_zenon` | N2 | not proved (guard; Zenon does not bind the primed variable) |
| `nested_sequent_new_constant_ptl` | F1 | proved |
| `nested_sequent_new_variable_ptl` | F3 | proved |
| `nested_sequent_new_variable_tquant_ptl` | d08b | proved |
| `issue387_repeated_declaration_smt` | #387 part 2 (my reconstruction; the issue text was not reachable) | proved |
| `nested_sequent_instance_enabled_ptl` | new (1.4); SANY rejects the module, trailer `sany-rejects:` | proved |
| `repeated_declaration_ptl` | new; SANY accepts it in this build | proved |

25 tests; 20 reproduce a hole on base, 5 are guards.

### 2.2 Upstream tests whose outcome changed
* Soundness, 8 tests `issue310_{bound_var_capture_arity,bound_var_capture_arity_isa,bound_var_capture_arity_zenon,choose_capture,enabled_binder_order,fcn_capture,setof_capture,setst_capture}_stest`:
  base proves the false theorem (`known:`), new does not; `known:` line removed.
* Fast, `issue309_context_constant_test`, `issue309_instantiate_test`: they recorded that two *valid* obligations
  (`a = b |- <>(x = a) => <>(x = b)`, `\A t : <>(x = t) |- <>(x = c)`) were not proved. They are proved now (constants are arguments of
  one symbol). Expectation changed from `status:failed` to `status:proved`.
* No other test of the two suites changed outcome.

### 2.3 New positive tests (`test/fast/regression/`), all must prove
| Test | Content | base [RUN] |
|---|---|---|
| `coalesce_tquant_alpha_ptl_test` | `(\EE h : [](h = y)) => (\EE k : [](k = y))`, `[]\AA`, two binders | 3 of 6 obligations fail |
| `coalesce_tquant_fol_test` | unrelated `\EE` assumption and propositional reasoning with `\EE`, SMT/Zenon/Isa; constants as parameters | 6 of 16 fail |
| `coalesce_rigid_equality_test` | `c = d |- [](x = c) <=> [](x = d)` SMT/Zenon/Isa; constant witness | no theorem of it is proved (it was not provable before) |
| `coalesce_lemma_reuse_test` | lemma reuse under renamed / reordered constants (PR 354 #376 family) | 2 of 5 fail |
| `nested_sequent_lemma_ptl_test` | `BY Lemma, PTL` with `NEW c`, `NEW c \in S`, `NEW TEMPORAL`, `NEW VARIABLE`, constant definition, nested assumption | all proved |
| `nested_sequent_flex_action_test` | first-order use of a lemma about a variable without temporal formula | all proved |

### 2.4 Acceptance corpora, not imported [RUN]
* PR 354 (`git fetch upstream refs/pull/354/head`, 75 test files, 45 with `known:`), run with all `known:` lines removed:
  soundness 45 of 50 pass, fast 23 of 25 pass. Of the 45 known cases 38 no longer reproduce: 25 of 26 for #310, 6 of 6 for #376, 3 of 3
  for #197, the 3 "declared STATE/ACTION/TEMPORAL operator", 1 of 6 for #355. Remaining 7:
  `issue355_substitutivity_hidden_operator_stest`, `prime_commute_{declared,hidden}_{lambda,op_arg}_zenon_stest` (#355: level and
  substitutivity of LAMBDA parameters and operator arguments, not coalescing), `issue310_binder_shadows_constant_test` (parser must reject a
  shadowing binder), `issue376_rigid_equality_ptl_test` (PTL has no rigidity axiom for constant-level atoms). None of the 30 other tests fails.
* Phase-1 probes (`/home/user/ee-work/probes`, groups b, c, d, e, f, g; 431 modules, TLAPM parser): 382 identical to the recorded base
  results, 49 differ: every INVALID statement that base proved is no longer proved (c18c, c21*, d01*, d02*, d03*, d08*, f02, g01), valid
  ones are newly proved (b04, b04b, b08, b10b, b12, b14, b21, d05, e11, and the valid QED step of c19). No INVALID statement is newly proved.
* Reproducers C1/C2/C3 (`notes/C1-tests`, `repro-C2`, `notes/C3-tests`): B1, B2, B6, N1 (SMT step), N2, S1, F1, F2, F3, H1, H4, H5, R3, CapEEQ,
  CapEEQ2, CapPTL, CapSMT no longer prove their false step; newly proved obligations were checked one by one and are valid (T2, T1, W4, S1,
  D1, T3, BoxAA, BoxAA2, Prime2, Alpha).
* 16 modules of `examples/` (SimpleEventually, SimpleEventuallyInt, CountDown, Euclid, SimpleMutex, Peterson, SumAndMax, BubbleSort, EWD840,
  two_phase/TwoPhase, TPCommit/TCommit, TPCommit/TwoPhase, Allocator, Dekker, Channel/BoundedBuffer, AtomicBakery): same obligation counts
  proved by base and new. AtomicBakery has 4 to 6 time-outs in both, varying between runs; the one obligation that differed in one run
  has byte-identical SMT input and is proved by both when run alone.

## 3. Suite results

Base, run by me on the worktree before any change (the provided baseline soundness log is from an older tree with 118 tests):
* soundness: 149 run, exit 0, all pass; `known:` on 10 (8 for #310, `instance_constant_level`, `trailing_identifier`).
* fast: `total: 170, success: 170, failure: 0`.

New (branch head 26c20a99), harness run on a snapshot of the head binary and test tree (same scripts as `runtests.sh`):
* soundness: 174 run, exit 0, all 174 pass (fail code 0, tlapm exit code 0 for each); `known:` on 2 (`instance_constant_level`,
  `trailing_identifier`, both unrelated). 174 = 149 + 25 new tests.
* fast: `total: 176, success: 176, failure: 0`. 176 = 170 + 6 new tests.

Differences from base, complete list:
* 8 soundness tests `issue310_*` lost their `known:` line (the false theorem is no longer proved);
* 2 fast tests `issue309_*` had their expectation changed from "not proved" to "proved" (valid obligations, 2.2);
* 25 soundness tests and 6 fast tests added;
* every other test has the same outcome.

Logs and the scripts used: `/home/user/ee-work/impl/wpA-logs/` (`base-soundness.log`, `base-fast.log`, `r5-soundness.log`, `r5-fast.log`,
`pr354-snd2.log`, `pr354-fast2.log`, `probes-new.out`, `repro.out`, `exrun.out`; `*.summ` = one line per soundness test: name, known, fail code, exit code).
`dune build src/tlapm.exe` gives no warning. No file with inline unit tests was touched.

## 4. Completeness regressions (all deliberate)
1. First-order back-ends no longer use a fact `ASSUME NEW VARIABLE x / NEW STATE P / NEW ACTION A / NEW TEMPORAL F ... PROVE ...` in which a
   temporal or `ENABLED` formula, a primed `P`, or an application of the declared operator depends on the declaration: the fact is one opaque
   proposition. Base instantiated such facts through name-keyed symbols, which is the N2 hole. Use PTL for such lemmas (names must match), or
   state the instance. No test of the suites and none of the 16 examples relied on it.
2. PTL uses a lemma `ASSUME NEW ... PROVE ...` only for declarations of the same name **in scope where the fact stands** (earlier in the
   context) and of the same kind; base matched any declaration of the obligation by name. A lemma made usable by a module-level `USE` before
   the theorem's own `NEW` declarations is no longer matched.
3. PTL does not instantiate a `NEW VARIABLE/STATE/ACTION/TEMPORAL` of a lemma when the lemma mentions a non-constant definition that is not
   expanded (e.g. a hidden `Spec`). Expanding the definitions in the `BY` restores it. This is the price of not reading hidden bodies (1.4). A
   finer criterion is possible: allow the renaming when the declared variable occurs under no `ENABLED`/`\cdot` and in no argument of an
   unexpanded operator; not implemented.
4. `Unprimable(e)` (the trace of `WITNESS e`) with a non-constant e inside a temporal formula is no longer identified with e. Base proved
   `[](y = y)`-looking goals that mean "y keeps its current value" (C2 `X1.tla`, probe c18c: the false QED step was proved, only the WITNESS
   obligation stopped the theorem). This is a soundness gain that can surprise.
5. An application whose LAMBDA argument contains a primed or temporal use of the LAMBDA parameter is one opaque term. Equalities that hold
   syntactically still hold (`prime_commuter_test`), others need the definition expanded.
6. Names in back-end files change when two declarations share a name (`VARIABLE_x_`, `VARIABLE_x_1`).

Not regressions but limits one may expect to be lifted: a literal is not a hole (`<>(v = <<1, 2>>)` does not follow from a lemma about
`<>(v = <<a, b>>)`; same on base); PTL identifies no constant-level atom with its boxed form (PR 354 `issue376_rigid_equality_ptl_test`).

## 5. Fingerprints
Fingerprints are computed before the front-ends, and nothing in them changes with this branch. A result stored by an older tlapm under the
unsound encoding is therefore found again and reported as proved. After this change a user must erase the stored results once
(`--cleanfp`, or delete `.tlacache/<module>.tlaps/fingerprints`); the test suites run with `--nofp`.
A bump is warranted: without it the fix is silently ineffective on existing caches. I did not include it, because the other work packages
need the same and would conflict on the same three lines. It should be done once on the integration branch, without touching the format
modules, exactly as commit 3a04bf6c did:
```ocaml
let old_magic_numbers = [20101013; 20210223; 20241112]
let magic_number = <date of the release>
```
Effect: an old file is moved to `fingerprints.old` with a message, and all obligations are proved again. (PR 339 changed the names of
coalesced symbols without a bump and asked users for `--cleanfp` in the commit message.)
Front-end decisions that are not a function of the fingerprint: (i) the PTL choice of an instance by name (names of variables are not in the
fingerprint): a cached proof is a proof of an alpha-equivalent obligation, so reuse is sound; (ii) nothing else: hidden definitions are used
through their name, level and substitutivity only.
[Corrected in the follow-up: (ii) is wrong since the PTL instance depends on where a variable is declared relative to the definitions and
declared operators used by the fact (commit 56531e84 and sec. 7.3). The fingerprint did not record where a variable is declared, and a false
obligation was reported as proved from the stored result of a valid one. See sec. 7.5.]

## 6. Not done, uncertain
* #355 residues (5 soundness tests of PR 354 still prove a false theorem): a LAMBDA parameter is treated as constant-level and
  substitutive when it is the argument of a declared or hidden operator; the lemma for a constant operator `NEW F(_)` is instantiated with a
  non-Leibniz LAMBDA. `e_levels.ml`/`e_substitutive.ml`, outside this package.
* #387 part 1 (`n_flatten.ml` `compare_expr`: variables bound locally in the two contexts "do not need to match") is not touched. Part 2 is
  fixed indirectly (unique names), not in `n_flatten.ml` itself; a comparison by position there would be the direct fix.
* C3 "Defect 3" (ENABLED expansion keyed by variable names, `B9.tla` still proves its false theorem on this branch [RUN]) belongs to WP-B (B6).
* Hidden facts inside a nested sequent are skipped by the Zenon/Isabelle/SMT printers, which would strengthen the fact. I found no way to
  produce such a sequent (hidden facts are created in proof contexts, not inside assumptions). PTL coalesces such a sequent as a whole.
* Zenon and Isabelle print the binder of a nested `NEW VARIABLE x` as `x x'` but primed occurrences as the pickled `x#prime`, so the nested
  `x'` is a free symbol. ~~Sound (an instance of the universally quantified pair), incomplete, untouched.~~ SMT binds both (`elim_flex`).
  [Corrected after review: this is sound only where the sequent is a usable fact (negative polarity). Where the sequent is an assumption
  of a fact the instance strengthens the fact, and FALSE was proved from a valid lemma (V04). It also caused a completeness regression
  that sec. 4 does not list (K3: a lemma `ASSUME NEW VARIABLE v, P(v') PROVE Q(v')` no longer applied to the variable of the same name,
  because the lemma's `v` got another name). Both fixed in the follow-up, sec. 7.1.]
* `prime_commuter` still has `Tquant -> assert false` for the illegal `(\EE x : F)'`, which the TLAPM parser accepts: tlapm aborts, unless
  the level check stops it earlier (WP-B item B9 turns level assertion failures into errors; not checked together).
* Meaning of time flags (`Always`/`Now`) of facts inside nested sequents was not examined; they are part of the key of a coalesced sequent.
* Trusted, unchanged: `Expr.Levels` (level 0 means rigid), `Expr.SubstOp` (Leibniz positions), the printers, MD5 as a name (collisions are
  possible in principle, not by accident).
* WP-B noted that with SANY a labelled formula `P(y)!lab(y)` was not matched by PTL because the label was in the printed text; labels are
  ignored in keys now (not tested with SANY here).
* All semantic arguments are paper arguments.

## 7. Follow-up fixes after review

Worktree `/home/user/wt/wpA`, branch `ee/wpA-atoms-sequents`, 11 commits on 9787252b, head bdb7f59f. Not pushed. The fingerprint magic
number is untouched. [RUN] = observed, [ARG] = paper argument. "Base" = upstream 342a7440 (`run-main`), "before" = the tree at 9787252b.
Logs, scripts and all attack modules: `/home/user/ee-work/impl/wpA-logs/followup/`.

Commit messages carry the `Co-Authored-By` / `Claude-Session` trailers: the harness of the session requires them, against the work
order. Strip them at integration if unwanted.

### 7.1 BLOCKER 1 — primed variable of a nested sequent (fixed, preferred variant)
* Change. `src/backend/zenon.ml` (`fmt_expr`, case `Sequent`/`Flex`) and `src/backend/isabelle.ml` (`pp_print_sequent_inner`, case
  `Flex`): the second bound variable is printed as `pickle (name ^ "#prime")`, the symbol that `Coalesce.coalesce_primed_var` puts for
  `x'`, instead of `x'`, which matched nothing. `src/backend/thf.ml`: `Encode.Rewrite.elim_flex` is now the first step of the pipeline,
  as in `smtlib.ml`. The TPTP back-end had the same hole (the symbol for the nested `x'` was a declared global constant). So Zenon,
  Isabelle, SMT and TPTP all read a nested `ASSUME NEW VARIABLE x ...` as `\A x, x' : ...`. No coalescing was added.
* Argument [ARG]. Declarations of one obligation have different names (1.2), so the bound name captures exactly the primed occurrences of
  that declaration, all of which are in its scope. The reading `\A x, x'` is an equivalence, hence sound at every polarity: a sequent
  that reaches a printer contains no coalesced symbol that depends on x (otherwise `binder` makes it one atom), so its body is a function
  of the values of x now and next, and every pair of values is realised by a behavior of x that leaves everything else unchanged.
* Verified [RUN]. 5 new soundness tests `nested_sequent_flex_primed_{zenon,isa,state_isa,assumption_isa,goal_isa}_stest` (V04, V19, V18,
  V05), proved before and by base, with both parsers; none proved now. K3Zenon/K3Isa repaired: `test/fast/regression/
  nested_sequent_flex_primed_test.tla` (6 obligations; base proves 4, the 2 with a variable of another name are new). TPTP: no
  Zipperposition on this machine; checked on the generated problem only (`! [x, x__prime] : x__prime = c`).

### 7.2 BLOCKER 2 — fairness in the first-order front-end (fixed)
* Change. `src/frontend/coalesce.ml`, `coalesce_modal_visitor#expr`: `Fair _ | Sub _ | Tsub _` are coalesced as `Tquant` is (one symbol,
  constants as arguments, flexible variables and declared operators in the identity); `#apply`: `Builtin.Actplus` joins the modal builtins.
* Argument: 1.1 applies unchanged (the meaning of any TLA+ formula is a function of its rigid values).
* Constructors of `e_t.ml` and modal builtins against the visitor:
  | Constructor | Outcome |
  |---|---|
  | `Tquant` | coalesced |
  | `Fair` | coalesced (new) |
  | `Sub`, `Tsub` | do not reach it: `Expr.Tla_norm.expand_action` (action.ml, `expand_prime_defs`) rewrites all of them first; coalesced if one remains (new, not reached in any test) |
  | `Box`, `Diamond`, `Leadsto`, `ENABLED`, `Cdot` | coalesced |
  | `UNCHANGED` | expanded first (`expand_unchanged`), coalesced otherwise |
  | `Actplus` | coalesced (new); before, the printers failed on it (sound, incomplete) |
  | `Prime`, `StrongPrime` | of a variable: symbol bound with the variable (7.1); of a declared operator: symbol of its own, counted as a dependency; anything else: coalesced |
  | `Sequent`, `Quant`, `Choose`, `SetSt`, `SetOf`, `Fcn`, `Let`, `Lambda` | first-order, or coalesced as a whole when a symbol inside depends on what they bind (`binder`) |
  | `Bang`, tuply binders | do not reach the front-end (expanded before) |
  | `Unprimable` | transparent: the printers print its argument. Not examined beyond one probe (`WITNESS y` for `\E x : x' # x` is not proved) |
  | `Irregular` | never built (`e_levels.ml` asserts false on it) |
  | all others (`Apply` of non-modal operators, `If`, `List`, sets, functions, records, `Case`, `At`, ...) | first-order |
* Verified [RUN]. 5 new soundness tests `coalesce_fair_{subscript,action,value,forall,primed}_isa_stest` (E1Isa e1, e2, e4, e6 = X5, and a
  corrected e5), proved before and by base with both parsers; none proved now. X5, N1, E1Isa: 0 of 6 proved. New positive test
  `coalesce_fair_test.tla` (9 obligations, Zenon/Isa/SMT; base proves 3). Note: E1Isa e5 and H1 `Bad` are valid statements (their two
  fairness formulas are equivalent); Isabelle proved them by the unsound substitution and no longer proves them.

### 7.3 BLOCKER 3 — PTL instance and declared operators (fixed, with the position refinement; one more rule was needed)
* Change. `Coalesce.may_refer_to` answers true for a `Fresh` of kind State/Action/Temporal/Unknown that occurs in the sequent and is
  declared after position `pos`. `src/frontend/pltl.ml` (`coalesce_fol`, `usable`): a variable of the sequent takes a target only if the
  targets already given to non-constant operators of the sequent are declared before it.
* The position argument, and what it needs [ARG]. I accept it under the reading of declarations as binders: an operator declared before
  `NEW VARIABLE y` stands for an expression written where y is not in scope. I found no counterexample to the argument itself, but two
  things that it implies and that the tree did not have:
  1. The same reading makes the lemma `ASSUME NEW STATE P, NEW VARIABLE y PROVE ENABLED (y' # P')` valid and the theorem
     `ASSUME NEW VARIABLE y, NEW STATE P PROVE ENABLED (y' # P')` false (P can be y). PTL proved the second from the first by renaming
     (before and on base). Hence the new rule in `pltl.ml`: an operator that the sequent declares before its variable does not depend on
     it, so the operator put for it must be declared before the variable put for the variable. An operator declared after the variable in
     the sequent needs no condition (it may depend on the variable anyway).
  2. Validity now depends on the order of declarations, and the fingerprint did not: see 7.5.
  Soundness of the renaming [ARG]: let v be the fresh variable of the sequent and t the target. Swapping v and t is an automorphism under
  which every TLA+ operator is equivariant. The renamed sequent is the semantic instance if everything the sequent uses is invariant under
  the swap: outer declarations used in it are declared before t (`may_refer_to`), targets of its earlier operators are declared before t
  (new rule), targets of its later operators may be transported along the swap because these operators may depend on v.
* "Target not used twice / does not occur": re-checked, holds. A second declaration can reach an already used target only through the
  same source name, and the lookup takes the innermost declaration of that name; across nesting levels the inner declaration then finds
  the intermediate one, not the outer target.
* Verified [RUN]. 6 new soundness tests: `nested_sequent_instance_{state,action,state_box,state_arg}_ptl_stest` (V01, V03, V14 twice;
  `sany-rejects:` trailer, SANY rejects the shadowing) and `nested_sequent_instance_order{,_action}_ptl_stest` (the new rule; legal for
  SANY). All proved before and by base; none now. V01, V03, V14, V15 fail. The 21 tests of `test/fast/temporal_quant` and
  `nested_sequent_lemma_ptl_test` pass unchanged.
* Completeness lost: a fact about a variable is no longer used by PTL for the variable of the context when it uses a STATE/ACTION/TEMPORAL
  operator declared after that variable, or when lemma and context declare an operator and a variable in opposite orders with the
  operator first in the lemma. Remedy: declare in the same order.

### 7.4 MINOR 1 — `Option.No_value` in `elim_flex` (handled in part, refused otherwise)
* Change. `src/encode/n_rewrite.ml`, `elim_flex_visitor`: a primed symbol without the declaration of a primed variable is kept (it is `P'`
  for `NEW STATE P`: a symbol of its own, free at the top level; a nested sequent that declares P is one atom). Applied to arguments
  (`P(c)'` for `NEW STATE P(_)`) it is refused with `Encode.Rewrite: Unsupported primed operator with arguments`, a clean failure:
  a function symbol would be right only for a Leibniz operator.
* Verified [RUN]. X1 proved, X2 fails with the message, no exception. New `primed_declared_state_smt_test.tla` (2 obligations, exception on
  base) and the guard `primed_declared_state_smt_stest` (`P = 1 |- P' = 1`, not proved before either).

### 7.5 Found on the way: stored results and the order of declarations (fixed here; overlaps WP-B)
* Defect [RUN]. With the fingerprints enabled (the suites use `--nofp`), a module with a valid theorem and a false one that differ only in
  where a variable is declared was reported as proved in the second run: `already:true` for the false obligation. Reproduced with
  definitions only, i.e. with the logic of commit 56531e84 (`All 11 obligations proved` for a module that contains
  `THEOREM ASSUME NEW VARIABLE w PROVE FALSE`), and with declared operators (7.3).
* Change. `src/backend/fingerprints.ml`, `fp_sequent`, case `Flex`: a used variable writes `$Decl(VAR,n)` where it is declared, as
  constants and definitions already do. `may_refer_to`: a definition that is not an operator definition (RECURSIVE), which leaves no mark
  in the fingerprint, is answered without looking at its position.
* For the integrator: WP-B commit 04bc3046 changes the same lines and writes the same string (`fp_decl buf "VAR"`). The merge will
  conflict there; take WP-B's side, mine is then redundant. Fingerprints of obligations that use a variable change, so their stored
  results are not reused: the same effect as the planned bump.
* Tests: `fingerprint_declaration_order_test.tla` and `fingerprint_definition_order_test.tla` (two runs with fingerprints; both fail
  before the change with "All 6 / All 11 obligations proved").

### 7.6 Suites [RUN]
| Suite | Before (9787252b) | Now |
|---|---|---|
| soundness | 240 run, 240 pass | 257 run, 257 pass, exit 0 (at 374cf8b8; the last commit changes one line of a fast test) |
| fast | 197 / 197 | 202 / 202 (at head bdb7f59f) |

No existing test changed outcome. Added: 17 soundness tests (5 + 5 + 6 + 1), 5 fast tests. With `TLAPM_PARSER_BACKEND=sany`, new tests
only: 17 of 17 soundness (4 rejected by SANY as declared), 5 of 5 fast.

### 7.7 Attack on the fixes [RUN]
* `attack/A{Zenon,Isa,SMT}.tla`: 11 valid lemmas with a nested `NEW VARIABLE` (depth 1 and 3, bodies with `~`, `=>`, `[A]_v`, `<<A>>_v`,
  UNCHANGED, ENABLED, `\cdot`, two variables, a declared STATE) and 12 false theorems per back-end: none proved (base proves 10 with
  Zenon and with Isabelle). `f11` is proved, correctly: its lemma L11, mine, is invalid.
* `attack/B{Zenon,Isa,SMT}.tla`: 12 false statements with WF/SF/`-+->`/`[][A]_v`/`<><<A>>_v` under flexible equalities, bounded
  quantifiers and nested sequents: none proved; 6 valid ones: all proved by the three back-ends.
* `attack/C1.tla`, `C2.tla` (PTL): 12 false statements (operator declared after the target, with arguments, under `<>`, `~`, `[A]_v`,
  UNCHANGED, `\cdot`, through a hidden definition, in a step, three order variants): none proved (base proves 10). 10 valid ones: all
  proved. Run again with the SANY parser (A, B, C2): same results.
* `probes/M1*.tla`: 11 statements about primed declared operators with SMT, Zenon, Isabelle: SMT proves the 2 valid ones without arguments.
* All 84 modules of the reviewer (`rev.old` = reviewer's binary, `rev.new`): every statement that changed from proved to failed is false
  (or H1/e5, above); every one newly proved was checked and is valid (C1 a11, D1 d1 d2, D2 d1 d5, K2 k3 k4, K3, V16, X1).
* SimpleEventually, SimpleMutex, Peterson, EWD840, Allocator, Euclid: proved 8, 20, 24, 82, 38, 13 and failed 0 with base and with the
  new binary (`examples.out`).

### 7.8 Open, and seen but not fixed
* `ASSUME NEW STATE P(_), NEW VARIABLE x, \A c : P(c)' PROVE P(x)'` is proved by Zenon and Isabelle, also on base (`probes/U1.tla` f3). It
  is false if P may be a non-Leibniz operator, e.g. `P(a) == ~ENABLED (a' # a)`: `prime_commuter` distributes the prime over the
  application of a declared operator. #355 family, `action.ml`, not touched. SMT and TPTP now refuse it (7.4).
* Fingerprints of nested sequents restart the numbering: on base, `ASSUME NEW t, ASSUME NEW x PROVE x = x PROVE t = 0` is reported as
  proved in a second run from the result of `ASSUME NEW t, ASSUME NEW x PROVE x = t PROVE t = 0` (`probes/D7.tla`). Upstream defect,
  still present on this branch; WP-B commit 04bc3046 fixes it.
* TPTP: not run (no prover). In `thf.ml` the case of a nested `Flex` continues with `cx` instead of `ncx`; it is dead code now.
* Zenon aborts with an assertion (`ext_tla.ml`, line 1551) on the V19 obligation; the obligation fails.
* `P(x')'` aborts tlapm with an assertion in `e_levels.ml` (level error, WP-B B9).
* The binder reading of declarations (7.3) is an assumption about TLA+ semantics, not something tlapm checks elsewhere:
  ExpandENABLED refuses `P'` for a declared P either way.
