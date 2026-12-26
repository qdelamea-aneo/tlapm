# Robustness of the OCaml code outside the rule checker

Worktree `/home/user/wt/ind-rest`, branch `ee/ind-rest`, from a85e7cef. 17 commits, not pushed.
Marks: [RUN] observed, [ARG] hand argument, [READ] from the code. Nothing here is [PROVED].

## 1. Soundness holes found

### H1. A constant module whose theorem has a non-constant NEW domain [RUN]
Module `ConstDomM`: `CONSTANT c`, `THEOREM T == ASSUME NEW y \in {c'} PROVE y = c`. `INSTANCE ConstDomM WITH c <- x` proves `x' = x` (4/4).
Default parser, on the branch and on upstream (run-main). SANY refuses the INSTANCE (level error).
Cause: `Expr.Levels`, case `Sequent`: the level of a sequent ignores the domains of its declarations, so the module counts as constant.
Reproducer: /home/user/ee-work/ind/rest/tmp/p1/ConstDom.tla
Fixed in 1885a400 (test `instance_constant_level_domain_test`).

## 2. Defects found that are not known to prove a false theorem

- D1 `Expr.Constness`: a hypothesis that carries the mark "constant" was skipped *without being added to the context* (wrong indices after it). Latent: the mark reaches a hypothesis through `@@` (it happened in a first version of D2). Fixed.
- D2 `I(a) == INSTANCE M` where M has an ASSUME: `I(2)!T` stopped tlapm (ARITY), and an instance with parameter of a module that contains such an instance failed an assertion. The assumption was outside of the LAMBDA. Fixed; both parsers now give `I(2)!T` the meaning `A(2) => T(2)`.
- D3 SANY: `I(2)!T` was read as `I!T` (arguments dropped), so `THEOREM I(2)!T BY I(2)!T` was a trivial identity between two ill-formed formulas [RUN]. I found no false theorem from it. Fixed.
- D4 SANY: `DEF I!A` for a named ASSUME stopped tlapm (row 6 of the examples). Fixed.

## 3. Random tests
Instances with parameters, and an instance of an instance (`Inner` in `Middle` in `Outer`), implicit substitutions by name; sequents as goals.
The four mutants that were not found are found (counts: cases in 3000 / 3000 / 64000/8 / 100000): constants rigid 3, definitions rigid 1, wrapper settled 6, PTL polarity 57 [RUN]. 20 000 cases without counterexample (before the last changes of the generator); 3 000 per property on the last code, 23 properties, 0 wrong [RUN].
The random modules can be read by SANY too: `TLAPM_PARSER_BACKEND=sany property_test.exe 15 5 "INSTANCE;INSTANCE of INSTANCE"`, with `JAVA_TOOL_OPTIONS` unset. Counts: 150 cases per property, 5 properties, 0 wrong (the sixth, nested with expansion, was stopped by its time limit); `proof_test`: 60 proofs, 3 290 obligations, ok [RUN, on 33aa56c3; the later commits change only levels and the action and PTL translations].

## 4. The obstacles of examples/REPORT.md section 7
- Row 6: fixed (D4).
- Row 1, `ASSUME NEW VARIABLE v, <primed hypotheses> PROVE ..` cited without PTL. Works with SMT, Zenon and Isabelle, both parsers, when the primes are visible: 13/13 theorems of a probe [RUN]. Still refused: a hidden definition of action level, `Next(v)`. Cause: `Coalesce` replaces `Next(v)` by a symbol that identifies `v`; as `v` is bound by the lemma, the whole lemma becomes one opaque symbol (correct, incomplete). Way around: `DEF Next` in the citing step (works in the probe: T1d, T2d, T4d). A fix would pass `v` and `v'` as arguments of the symbol of an action definition without ENABLED: a change of the trusted translation, not done.
- Row 7, `[]A` with `A == [B]_v`: the default parser accepts `[]` and `<>` of any action, `[](x' = 1)` too (upstream does the same) [RUN]. It is a formula of raw TLA with a clear meaning; what is lost is invariance under stuttering, which `E_tquant.wf` checks for itself where it is needed. Not changed: a refusal would break existing proofs (`BY PTL DEF Next`) and gains no soundness.

## 5. `Expr.Provenance` (committed)
`mark_derived` is the only function that adds the mark (the property is no longer exported); `mark_assumed` removes it where an assumption is created, so a mark never comes from the node that gives the location. Mapping functions (substitution, expansion, normalization) keep the mark on purpose.
Test `test/ocaml/proof_test.ml`: random proofs (theorems, steps, ASSUME, CASE, SUFFICES, PICK, HAVE, TAKE, USE, HIDE, DEFINE, instances with and without parameter); the assumptions in scope are computed from the structure while the text is written and compared with `Provenance.assumptions`, before and after expansion and normalization. 600 proofs, 34 285 obligations, 9 222 citations: no difference [RUN]. 9 mutants of the marking, all found [RUN].
Limit: proofs with constant-level formulas only; the `dune` test uses the default parser (SANY: 60 proofs by hand, section 3).

## 6. Reserved names of the wrappers
Kept as names. A constructor of `Builtin` would have to be known by `e_tquant.ml` (it compares names), which another branch changes: after a merge the old comparisons would compile and never match. Evidence instead: in both languages `$` and `$$` are the only tokens with a `$`; test on 20 000 random texts for the lexer of the default parser, and `instance_wrapper_internal_name_test` for both parsers [RUN]. For SANY, that its XML contains no other name with `$` than those of its built-in operators is a hand argument.

## 7. R6: levels and names (committed)
Two separate dangers:
- Two parameters or declarations with the same name. The computation only confuses them in the safe direction (larger level, more dependencies). Test "levels, equal names": all names replaced by one name; no level and no dependency smaller, 4 945 random obligations [RUN]. By hand: probes with the same names, higher-order, LET: no false theorem [RUN].
- **A stale annotation: found.** `Property.(@@)` copies the level of an expression to another one built from it. After `ENABLEDrewrites` / `ExpandENABLED`, `(\E b \in S : A) \/ (\E b \in S : B)` with an action in `S` had the recorded level 0 instead of 2 [RUN, random test]. I did not find a false theorem that uses it. Fixed for all callers: an annotation now contains the node it was computed for and is ignored on any other. A reader that finds no annotation stops tlapm instead of using a wrong level. Test "levels, records": 2 886 obligations, no annotation too small (20 of 3 000 were before) [RUN].
- The first version of this fix (2b9fcf45) broke tlapm, because later passes read annotations of expressions that had been rebuilt:
  - fingerprints: `Not_found` on almost any file. Levels are now computed last, where they are read (0e6161f3). The test "fingerprints" now has definitions and finds this mutant in 97 of 1 000 cases [RUN].
  - `Coalesce`: the mark `Unprimable` on a constant was no longer recognised. Now removed by a pass that does not use recorded levels (2a553705).
  - after the primes have been distributed, `D(1, 2)'` is `D'(1, 2)`, a form to which `Expr.Levels` gave arity 1: stop with ARITY. Fixed twice: names computed first (9cd81571), and the prime of an operator has the arity of the operator (23c7e64d). Test `primed_application_hidden_test`. The random tests now count an ARITY error as wrong.
  The `dune` tests alone had not seen these three regressions; the suites and new probes did. Do not use the commits between 2b9fcf45 and 23c7e64d alone.
- LAMBDA parameter with the name of an outer declaration (`shadows` in e_levels.ml): a mutant without this case is found, but rarely: 1 case in 12 000, none in the default count of `dune runtest` [RUN].
Names are kept (positions would break annotations of shifted expressions).

## 8. Audit of INSTANCE: what was looked at
| Case | Evidence |
|---|---|
| nested instances, parameters, operator arguments, implicit substitution by name, capture | random tests (section 3) and reading of `m_elab.ml` |
| assumptions of the module | with `I(a)`: D2. `I!T` means `A => T`; a false assumption never gave FALSE, both parsers [RUN, probes] |
| temporal theorems | `ASSUME []P PROVE []Q` in the module, used through an instance: accepted with `[]P`, refused with `P`, both parsers [RUN] |
| LOCAL definitions and instances | the local operator of the module and an outer one of the same name are not confused; a LOCAL instance is seen through EXTENDS by the default parser, not by SANY (incorrect, but no false theorem) [RUN] |
| INSTANCE in LET | default parser: stopped ("Module unknown") in a definition before the first theorem, upstream too. Fixed (9d8f4785, test `let_instance_in_definition_test`). SANY: accepted for a module of its own file that the module also instantiates elsewhere, but the definitions used by the instance stay hidden symbols (incomplete); otherwise "Definition .. is not visible here" or "Multiply-defined module" (upstream too) [RUN]. Not changed. |
| INSTANCE in a DEFINE step | default parser: definitions work, citing a theorem `I!T` stops tlapm. SANY: refused ("not supported") [RUN]. Not changed. |
| `INSTANCE M` that defines again an operator of the outer module | the last definition counts, both parsers; no confusion found [RUN]. TLA+ forbids it. |
| `BY I!T` without arguments, for `I(a)` | accepted by the default parser; the fact is a LAMBDA that no prover can use [RUN] |

## 9. The diff with upstream, read again
Read: the diff of src/module, src/proof, src/frontend, src/encode, src/backend and src/expr without e_tquant.ml.
- About 40 files now have the code of upstream again where the branch had only removed dead code or reformatted (f4f33d39, a2765762, 2351e729), and the build flags of src/dune are those of upstream.
- Found while reading and checking again: D1, the regressions of section 7, the module of an INSTANCE in LET.
- Kept, but not needed by `\EE`: `expr.mli` written with aliases (3af8cabe, about 1 000 lines). Upstream's form would repeat the interfaces of 8 new modules, and the other branches add lines to it. Better as a separate pull request, before the others.
- The magic number of the fingerprint file is 20261229: old results are not used.

## 10. Final runs (both parsers, commit 23c7e64d, the last of the branch)
| Suite | default | sany |
|---|---|---|
| test/fast | 265/265 | 265/265 |
| soundness_tests, `_test` | 32/32 | 32/32 |
| soundness_tests, `_stest` (must fail) | 462/462 | 462/462 (54 of them declared as rejected by SANY) |

`dune build @test/ocaml/runtest`: ok; the random properties also with 3 000 cases each, 0 wrong.
`dune build @src/runtest`: the unit tests pass. The cram test `src/tlapm.t` fails in this environment (no zenon in the build tree), at a85e7cef too; its two commands run by hand with the backends in the PATH give the expected text.
`dune build @lsp/runtest`: 2 of 3 inline tests fail ("Unknown module FiniteSets": no installed library in the build tree), at a85e7cef too.

## 11. Not done, open
- Row 1: hidden action definitions applied to a bound variable (section 4).
- `DEFINE I == INSTANCE M` with `I!T` (section 8).
- Wrapper names are still names (section 6): change them together with `e_tquant.ml`, after the merge.
- `proof_test` (Provenance): constant-level formulas only.
- tlapm stops its provers with SIGHUP (upstream too). Under `nohup` this signal is ignored, the provers stay alive after their timeout and overload the machine: about 40 z3 processes of my first suite run, stopped. Start suites with the default action of SIGHUP (`/home/user/ee-work/ind/rest/dflhup.py CMD`). The other agents can have the same problem.
- With `JAVA_TOOL_OPTIONS` set, `--parser sany` can fail with "XML parsing failed": it works when the variable is unset [RUN]; probably the line that Java then prints. Unset it (the scripts do).
- Nothing here is machine-checked: the translations and the elaborator stay in the trusted base.
