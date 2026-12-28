> Copy of the working document `ind/final/FINAL.md`. Absolute paths were shortened, and the commit of the
> upstream binary `run-main` was corrected: it is 342a7440, not the merge base that the original named. The paths, the binaries `run-*` and
> the scripts that it names belong to the working directory, which is not in the repository.

# Final check before publication

Commit: **7c583da4** (branch ee/ind-final), tree clean. Binary: md5 85aff604da58dd47c37bfafc35e46bc4, frozen with library, tests and examples in
`run-final-last` (`snap.sh run-final-last`).

"159af85c" below: the run used the binary of the merge (md5 34bb96a95c4ec89438974f5e4ff210fd, `run-final-suite`). Between the two only
`src/sany/sany.ml` changed in the code (+14 -2: where the text of a module is searched), which the default parser does not use. So the results
of the **default** parser at 159af85c hold for 7c583da4. For SANY the changed branch is reached only where the old program stopped with an error.

## Verdict

- **No false statement is proved on its own**, in any suite or reproducer that was run (section "Reproducers" for the limits).
- All test suites pass with both parsers. Library, examples and real modules are as expected.
- **One defect was found here and repaired** (1f45896c, test in 7c583da4): with SANY, a module that stands after the first one in the root file
  and extends two modules was refused. It was made by 50bffe40 (after 0de92468); it refused the legal file `braf/BufferedRandomAccessFile.tla`.
- What fails: 4 obligations of EWD998_proof (they fail upstream too). Open points: at the end.

## Tests per suite and parser

`shard.sh SUITE PARSER i n RUN TREE`, lines in `done.txt`, logs in `logs/`. Each count below was checked against the list of files of the suite.

| Suite | Files | Default | SANY | Commit |
|---|---|---|---|---|
| fast (`test/fast/**/*_test.tla`) | 369 | 369 pass | 369 pass | 7c583da4 |
| sfast (`test/soundness_tests/*_test.tla`) | 51 | 51 pass | 51 pass | default 159af85c, SANY 7c583da4 |
| soundness (`*_stest.tla`, false theorems) | 554 | 554 not proved | 554 not proved: 481 fail, 73 rejected with the expected message | same |
| reasons (`tquant_check_reasons.sh`) | 100 | 100 ok | 90 ok, 10 rejected by SANY | same |

**Do not use the lines "fast sany" of 02:08 and 02:09 in done.txt** (183 + 184): leftover files of older runs were in the first half, so 73 of the
368 files were not run. The run above is complete, on a clean tree.

Unit tests, `last/dune.sh` (`dune build -j 1 --force @DIR/runtest`) at 1f45896c (the code of 7c583da4), all exit 0:

| Tests | Result |
|---|---|
| src, inline | exit 0 (100 `let%test` by grep), 4 s |
| test/ocaml | exit 0, "20223 checks, 0 wrong", "300 proofs, 15452 obligations, 4170 citations: ok", WRONG 0 in all lines, 29 s |
| test/parser, default | 442 cases OK, 14 skipped |
| test/parser, `TLAPM_PARSER_BACKEND=sany` | 442 cases OK, 38 skipped, 155 s |
| test/cli | 39 tests OK |
| test/sany/equivalence | 31 tests OK, 41 s |
| LSP, default / SANY | 24/24 and 24/24 |

## Reproducers of false theorems

Three sets, both parsers:

- `hand.py` (sets ptrous, encode, encgen, leibniz, pairs, ee, sany2): 732 runs at 159af85c; `last/cmphand.py`, `last/cmpold.py`.
- `last/runjobs.py`: 1835 modules, nearly all written by hand, in audit/, final/regress, final/merge2, final/attack, report/code/partie3/trous and the folders
  of the repairs. 1687 with the default parser and all with SANY at 159af85c, 148 with the default parser at 7c583da4. Default: 9608 statements,
  4703 proved. SANY: 4365 proved.
- `report/code/partie3/trous/OuvertTrace`, both parsers, 7c583da4.

`last/contra.py` lists every proved statement that is contradictory or marked false (78 with the default parser, 64 with SANY). Each was read, and run
alone in its module where needed (`last/alone.py`):

- **False and proved without a failure or an unproved statement behind it: none.**
- Statements that follow from another statement that fails, is OMITTED, or has no proof. TLAPM takes a cited statement as true and reports its own
  failure where it is stated. This includes THEOREM FALSE in TrouEnabledRules (1/15 fails: lemma L) and TrouRewrites (1/13 fails: lemma A).
- Statements in modules that extend or instantiate a module with a failing theorem. TLAPM checks only the module it is given (documented).
- Wrong marks: merge-1 g4, g5, sany2 n6, n7, r2-semantics F10, r2-structure Z1 F18, r2-readers e2 Bad3, Bad4 are true.
- `defauts/src/Replaced` and `t/shadow`: a user file replaces a library module and states a false theorem without proof. TLAPM warns and goes on.

Holes shown in the report (`report/code/partie3/trous`), both parsers: OuvertCapture 6/7, OuvertLocal 0/1, OuvertTrace 7/8, TrouTemps 7/8,
TrouEnabledRules 14/15, TrouRewrites 12/13 proved, always with a failure; TrouInstance refused. **The saved logs `Ouvert*.corrige.*` and
`TrouInstance.corrige.*` say "All ... proved": they come from an older build and must be made again before the report uses them.**

Not run again: modules made by generators (audit/*fuzz*, final/attack/names-v4-0/w, temporal-rules-end-to-end-0/{n,r1,r2,u,u3}, sany-front-end-0/cmp ...).

Time limits: names-3 `perf2` (20 instances of a module that extends 5 large ones) needs 143 s and 2.8 GB with `--noproving`, the same at 0de92468; the cost
grows with the square of the number of instances (1: 0.8 s, 3: 3.3 s, 6: 11.4 s). r2-readers `sem` passes 120 s only because its many false theorems wait for provers.

## Library and examples

| What | Command | Default | SANY |
|---|---|---|---|
| Library, 13 `*_proofs.tla` | `last/lib.sh PARSER` | 1989/1989 (159af85c), wall 208 s, cpu 64 s | 1989/1989 (7c583da4), wall 194 s, cpu 131 s |
| examples/temporal_quantifiers | `check.sh [--parser sany] --threads 2` (7c583da4) | 64 ok, exit 0; 49 modules, 5606 obligations, 415 s for these | 64 ok, exit 0; same 5606, 447 s |

The other 15 examples are negative controls: false variants that must fail, and do. LockHS passes with both parsers on the quiet machine (279/279); under
load it lost 2 obligations once with SANY.

Library, obligations: AuxClock 38, AuxHistory 37, AuxInsert 42, AuxKernel 4, AuxProphecy 29, AuxProphecyArray 80, AuxStutterSet 124, AuxStuttering 42
(396 for the new modules), BagsTheorems 102, FiniteSetTheorems 670, NaturalsInduction 278, SequenceTheorems 156, WellFoundedInduction 387.
Peak memory below 200 MB, but for NaturalsInduction with SANY: 114 MB or 1054 MB in two equal runs (`time` also counts the provers).

## Real modules, with provers (7c583da4, 2 threads, quiet machine)

`attack/real-specifications-0/ex/run.sh`, `last/bakery.py`. Reference: `attack/real.md` (0de92468).

| Module | Default | SANY | Reference |
|---|---|---|---|
| EWD998_proof | 844/848, 188 s | 844/848, 196 s | 844/848; lines 492, 586, 640, 712, as upstream |
| BPConProof | 1158/1158, 265 s | 1158/1158, 268 s | same |
| VoteProof | 830/830, 71 s | 830/830, 68 s | same |
| LockHS | 279/279, 19 s | 279/279, 16 s | same |
| AtomicBakery | 108/108, 28 s | 108/108, 29 s | same; upstream 28 s, 27 s |
| AtomicBakeryWithoutSMT | 471/471, 10 s | 471/471, 10 s | same; upstream 10 s, 11 s |

## Collection, `--noproving`, against run-m4 (0de92468)

`last/np.py` at 159af85c, summary `last/npsum.py`.

| Files | Default | SANY |
|---|---|---|
| 430 files of the collection (list.txt) | 18064 obligations = run-m4, same text everywhere | 18064 = run-m4, same text; 6 files (standard modules) newly accepted, **1 lost: braf, repaired in 1f45896c and accepted again** |
| 622 files: upstream tests, examples, library, community modules (list2.txt) | 13664 = run-m4 | 13565 = run-m4 |

In the second list the text differs in 3 modules (FiniteSetsExtTheorems, FunctionTheorems, SequencesExtTheorems _proofs): the names bound by LAMBDA, which
run-m4 printed wrongly (`LAMBDA x : x_1`).

## Time and memory, `--noproving` (`last/perf.py`, 7c583da4; cpu s / MB; upstream 342a7440)

| Module | Parser | Upstream | Branch |
|---|---|---|---|
| VoteProof | default | 27.8 / 1003 | 11.1 / 78 |
| VoteProof | sany | 29.8 / 1034 | 15.1 / 181 |
| BPConProof | default | 178.5 / 3773 | 69.2 / 180 |
| BPConProof | sany | 195.5 / 3775 | 82.1 / 306 |
| EWD998_proof | default | 55.1 / 1732 | 21.4 / 91 |
| EWD998_proof | sany | 59.8 / 1749 | 27.1 / 207 |
| EWD998PCal_proof | default | 25.4 / 1223 | 17.7 / 91 |
| EWD998PCal_proof | sany | 27.4 / 1252 | 20.7 / 190 |
| LamportMutex_proofs | default | 15.2 / 689 | 7.8 / 70 |
| LamportMutex_proofs | sany | 17.8 / 688 | 10.5 / 180 |
| Barriers | default | 25.6 / 1064 | 11.1 / 70 |
| Barriers | sany | 24.3 / 1111 | 15.0 / 188 |
| EWD687a_proof | default | 20.0 / 711 | 9.1 / 60 |
| EWD687a_proof | sany | 23.6 / 720 | 12.9 / 167 |
| bcastByz | default | 48.7 / 1858 | 16.9 / 93 |
| bcastByz | sany | 52.0 / 1835 | 20.5 / 198 |
| LockHS | default | 4.6 / 212 | 2.9 / 43 |
| LockHS | sany | refused, 2.5 / 146 | 5.5 / 160 |
| tcp_proof | default | killed (memory) at 441.9 / 13583 | 179.4 / 399 |
| AtomicBakery | default | 0.6 / 39 | 0.5 / 26 |
| AtomicBakery | sany | 1.7 / 95 | 1.6 / 93 |
| AtomicBakeryWithoutSMT | default | 2.5 / 137 | 1.8 / 35 |
| AtomicBakeryWithoutSMT | sany | 4.2 / 139 | 3.5 / 123 |

## Sizes

Base for all differences: upstream main 342a7440. Commit measured: 7c583da4.

| What | Command | Value |
|---|---|---|
| Commits since the base | `git log --oneline 342a7440..HEAD \| wc -l` | 348 |
| OCaml of `src/`, upstream | `wc -l` of all `.ml`, `.mli` at 342a7440 | 58251 |
| OCaml of `src/`, HEAD | same | 62160 |
| same at 33283c5c / 0de92468 | same | 60417 / 61924 |
| All files | `git diff --shortstat 342a7440..HEAD` | 1189 files, +63573 -8115 |
| Since 33283c5c, all / `src/` | `git diff --shortstat 33283c5c..HEAD [-- src]` | 351 files +9343 -1720 / 64 files +3354 -1611 |
| Since 0de92468, all / `src/` | same | 80 files +2334 -421 / 29 files +638 -402 |

By area, `git diff --numstat 342a7440..HEAD`:

| Area | Files | Added | Deleted |
|---|---|---|---|
| src/expr/temporal_quantifiers (new) | 9 | 3051 | 0 |
| src, rest | 124 | 8923 | 8047 |
| lsp | 1 | 51 | 3 |
| library | 18 | 1203 | 5 |
| examples | 125 | 9809 | 0 |
| test/fast | 269 | 6379 | 16 |
| test/soundness_tests | 525 | 8243 | 34 |
| test/ocaml | 16 | 6516 | 0 |
| test/parser, test/cli, test/bugs, test/TOOLS | 5 | 110 | 9 |
| verified, `.thy` | 28 | 7455 | 0 |
| verified, rest | 10 | 452 | 0 |
| doc/temporal-quantifiers/exploration (working notes) | 55 | 11025 | 0 |
| doc, rest | 1 | 320 | 0 |
| README.md, .github, misc | 3 | 36 | 1 |

src/expr/temporal_quantifiers, `wc -l`: ee_checker.ml 1137 (generated by Isabelle), ee_translate.ml 581 + .mli 102, ee_explain.ml 542 + 18,
ee_print.ml 337 + 34, ee_search.ml 253 + 47; total 3051, of which 1914 written by hand.

Isabelle, `wc -l verified/temporal_quantifiers/**/*.thy`: 2394 (semantics and rules) + 2393 (checker) + 2419 (proofs) + 249 (zfc) = 7455 lines in 28 files.

## Digest of the exported checker

No `.thy` file changed since 0de92468: `git diff --stat 0de92468..HEAD -- isabelle '*.thy'` is empty. So Isabelle was not run again;
the last build and export was at 0de92468 (attack/real-specifications-0/isa.log: check exit 0, export exit 0, zfc exit 0).
- `md5sum src/expr/temporal_quantifiers/ee_checker.ml`: faf04da9663a9c68c53909687cf3211b, the same at 0de92468.
- digest of Syntax.thy, Checker.thy, Checker_Export.thy: 521067a55f54ae992327dd3319dec3c2, equal to the header of ee_checker.ml.
- digest of the code: b3a24c65eb5894a907823154f78ac30f, equal to the header. test/ocaml/export_test checks both.

## Review of the source

All added lines of `src/` in 33283c5c..HEAD were read. No stray debug print, absolute path, personal data or model name in src, lsp, library, test, examples.
Repaired: the names of two files in verified/temporal_quantifiers/proofs/README.md (1cc127c9).

## Open points

- `doc/temporal-quantifiers/exploration` (55 files, 11025 lines of working notes) is in the branch. 48 files have absolute paths, and some notes name tools. Not changed: decide before publication whether this folder goes with the branch.
- A user file that replaces a library module gives a warning, not an error (what it states without proof is taken as true).
- LSP with SANY: `check_standard_modules` is not called.
- A rule accepted just before a time-out is counted as proved and also reported as an internal time-out.
- The default parser refuses a legal `D!lab` when the label is in the domain of a tuple quantifier; SANY accepts it.
- Instances of modules that extend large libraries: the cost grows with the square of their number.
- The saved logs `*.corrige.*` in report/code/partie3/trous are partly out of date (see "Reproducers").
- Isabelle was not run (no .thy file changed). The generated modules of the older searches were not run again.
