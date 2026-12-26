# Merge of the four branches

Worktree `/home/user/wt/ind-merge`, branch `ee/ind-merge`, from `ee/ind-ocaml`. Nothing is pushed.
Marks: **proved** (Isabelle or tlapm), **run** (a test or a measure), **read** (a hand argument), **not done**.

All numbers are for commit **3f09b8bc**, unless another commit is named. The last commit, **664fa195**, changes one line of a
unit test; the binary built from it is identical (same checksum).

## 1. Result

- The three branches are merged: `ee/ind-rest` (a1527309), `ee/ind-isa` (adeca6be), `ee/ind-lib` (2b0b5c32).
- **No soundness problem was found by the merge.** All false theorems of the soundness suite are refused, except one known
  test of upstream about the default parser (section 4). (`ee/ind-rest` had found and fixed one hole that upstream also has: a constant module whose theorem has
  a `NEW` with a non-constant domain; see section 1 of `ocaml-rest-report.md`. Its test is in the suites below.)
- **The merge brought a large slowdown and one upstream example ran out of memory. Both are fixed** (section 3). The cost that
  remains: up to 30 % more memory than upstream on the biggest example.
- The four pragmas EEHistory, EEClock, EEPace, EEProphecy and their rules are gone from the code, the library, the tests, the
  examples and the user documents. They are named only in historical exploration reports (`doc/temporal-quantifiers/RAPPORT.md`, which starts with
  a note that says so, and `doc/temporal-quantifiers/exploration/`). There is no prototype directory.
- `AuxKernel_proofs` proves TRACE and INSERT with EETrace and EEInsert; no OMITTED is left there. The only OMITTED of the
  examples is in the negative control `NegQueue.tla`, on purpose.
- The committed `ee_checker.ml` is exactly what Isabelle generates (`export.sh --check`).

## 2. Commits

| Commit | Content |
|---|---|
| a1527309 | merge of ee/ind-rest; conflict in `test/ocaml/dune` only (all test programs are kept) |
| adeca6be | merge of ee/ind-isa; no conflict |
| 2b0b5c32 | merge of ee/ind-lib; conflict in `tquant_reasons.txt` only (98 entries) |
| 683c4ba4 | the check of reasons knows the tests that SANY rejects |
| c1a493fc | one README for the verified rules; scripts without fixed paths; two Isabelle reports moved to the exploration documents; `trace_checker.py` deleted (its function is in `trace.py`) |
| f8f35bf4 | comments only |
| 7d481e5d, 3f09b8bc | the slowdown (section 3) |
| 664fa195 | `translation_test`: an obligation that is too large counts as refused, as in tlapm |

## 3. The regression, and the fix [run]

`ee/ind-rest` made a level annotation valid only for the node it was computed on, which closes a soundness gap. The analysis
of Leibniz operators copied every expression, so all annotations became invalid and the levels were computed again for each
obligation. Now this analysis returns an expression without a sequent as it is (7d481e5d). The level of an identifier is
also read from its declaration without splitting the context (3f09b8bc). The rule for a valid annotation is unchanged.

| tlapm on | upstream | before the fix | now |
|---|---|---|---|
| VoteProof, no provers | 30 s, 0.98 GB | 73 s, 1.90 GB | 27 s, 1.14 GB |
| BPConProof, no provers | 224 s, 3.9 GB | not measured | 168 s, 5.0 GB |
| BPConProof, with provers | 413 s, 4.0 GB | killed, out of memory (6.6 GB) | 310 s, 5.1 GB |

"Before the fix" is 2b0b5c32 or f8f35bf4 (same code). All are single runs; in the final run of the examples BPConProof took 309 s (default) and 314 s (SANY), upstream 409 s (SANY). The "no provers" run of BPConProof with upstream shared the machine with two others.
The extra memory: each annotation keeps a pointer to the node that it describes (read, not measured apart).

## 4. Runs, both parsers [run]

Frozen copy of binary, library, tests, examples; `--threads 2`; 3 shards at a time. No test failed, so only `AtomicBakery` was run again alone.

| Suite | Default parser | SANY |
|---|---|---|
| fast (`*_test`) | 260/260 | 260/260 |
| soundness, theorems that must be proved | 43/43 | 43/43 |
| soundness, theorems that must be refused (425 files) | pass | pass |
| reasons of the refusals of the rules (98 files) | 98 | 88, and 10 rejected by SANY with the expected message |
| library, `Aux*_proofs` (8 modules) | 396/396 | 396/396 |
| library, other modules (5) | 1593/1593 | 1491/1491; BagsTheorems is rejected, as with upstream |
| `examples/temporal_quantifiers`: 43 modules | 4490/4490 | 4490/4490 |
| ... 13 negative controls | 53 false theorems, 53 failed obligations | same |
| Isabelle from scratch: 4 sessions | all finish, exit 0 | |
| plain `dune runtest` in a complete build | exit 0: 417/417 `*_test`, 425 `*_stest`, unit tests, LSP tests, cram test | not run (its default is the default parser) |

Unit and random tests: `dune build @test/ocaml/runtest` passes with 0 WRONG. Larger random runs, all with 0 WRONG:
translation 60000 cases (54954 agree, 5046 refused) and translation of temporal formulas 60000 (20 seeds, 664fa195); rules EEIntro
and AAElim, 40000 obligations each; the properties of levels, INSTANCE, ENABLED and normalisation, 3000 cases each.
One defect of the test itself was found: with 40000 cases it stopped at an obligation that is too large, an exception that tlapm turns into a
refusal and the test did not. Fixed. One case of this seed is still too slow for the evaluator of the test, so I used 20 seeds of 3000 cases.

### Upstream examples (37 files with proofs, both parsers, against unmodified upstream)

No regression. 34 files: all proved with both binaries and both parsers. The three others behave as with upstream:

- `AtomicBakery`: 2/108 fail, the same as upstream. In the parallel run a third one failed (line 297, both parsers), a prover near its time limit. With
  one other example running, 3 runs of each of three binaries (merged, merged before the fix, upstream) give 2/108 each time; SANY, alone, 2/108 twice.
- `VoteProof`: 8/788 fail, the same 8 lines as upstream.
- `BoundedBuffer`: 204/204 with the default parser; SANY rejects it, with upstream too.

### Why the false theorems are refused

A false theorem counts as refused only if an obligation is not proved. Classification of the 425 files, one run each:

| Reason | Default | SANY |
|---|---|---|
| a rule for `\EE`/`\AA` refuses | 92 | 83 |
| every prover answers "not proved" for a failed obligation | 181 | 150 |
| another method refuses (ENABLEDrules, LevelComparison, ExpandENABLED, SMT translation) | 50 | 41 |
| at least one prover stopped at its time limit | 101 | 95 |
| the parser rejects the file | 0 | **56** |
| proved | **1** | 0 |
| crash | 0 | 0 |

- **The one that is proved** with the default parser is `trailing_identifier_stest`: `Left == TRUE C` is read as `Left == TRUE`.
  It is a defect of the default parser, the test says `known:`, and upstream does the same [run]. SANY rejects it.
- **56 files are rejected by SANY** and so test only the default parser. All give the message that the test declares. By family:
  `define_instance_constness_*` 8, `instance_wrapper_*` 9, `tquant_*` 10, `instance_parameter_*` 5, `nested_sequent_instance_*` 5,
  `instance_time_nested_hyp_*` 4, `levelcomparison_*` 4, `issue355_substitutivity_*` 3, `issue235_set_enum_*` 2, and
  `auxlib_level_parameter`, `enabledrules_declaration_kind`, `new_bound_temporal_domain_time`, `step_time_new_bound_take`,
  `theorem_cited_in_own_proof_time_case`, `trailing_identifier`. The ten `tquant_*` are `aaintro_action_antecedent`,
  `eeelim_{boxed_action, case, have, shadow_conclusion, take, temporal_param, tsublax}`, `eeintro_eq_side_shadow`, `wrapper_nested_absurd`.
- **Time limits**: a time limit is weaker evidence than an answer. The 101 files were run again with limits six times longer:
  none is proved (100 end at the limit again, 1 with an answer of every prover). So for them the evidence is that no proof was found.

## 5. Size of the trusted code

Lines of OCaml that must be right for a proof with `\EE` to be right, beyond what every proof of tlapm needs. In
parentheses: without comments, blank lines and tests.

| | Before (a85e7cef) | Now |
|---|---|---|
| Generated from Isabelle | 0 | `ee_checker.ml` 1081 (982) |
| Hand-written: rules | `e_tquant.ml` 2467 (1834) | none |
| Hand-written: translation to the checker, call of the checker | - | `ee_translate.ml` 578 (468), start of `e_tquant.ml` 57 (48) |
| Hand-written: marks of proved facts | `e_provenance.ml` 51 | 58 (39) |
| Hand-written: wrappers | `e_wrapper.ml` 105 (77) | 105 (77) |
| **Hand-written, total** | **2623** | **798** |

- The hand-written trusted part is 70 % smaller, and what is left contains no inference rule.
- Not counted, the same before and now: the few lines of `prep.ml` that call the rules and the back-end pragmas.
- Not trusted: the search for a witness (`ee_search` 229), messages (`ee_explain` 541, `ee_print` 306). An error there can only refuse a proof.
- Trusted before and now, for all proofs: parsers, elaboration, `INSTANCE`, substitution, levels, proof generation, the
  coalescing and the provers. For the generated part one also trusts Isabelle, its code generator and the OCaml compiler.
- The library adds no trust beyond the two closed formulas TRACE and INSERT, which the checker accepts literally and whose
  validity is proved in Isabelle.

## 6. What is proved, what is read

- **Proved** (Isabelle, no axiom, no unfinished proof): the checker accepts only valid obligations of its model; TRACE and INSERT; the
  model of marks and times; an instance of the semantics in ZFC.
- **Proved** (tlapm): all principles for auxiliary variables, as TLA+ theorems of the library.
- **Read**: the model of proof generation agrees with the code (table in `verified/temporal_quantifiers/proofs/README.md`);
  the translation from tlapm expressions to checker terms. The latter is also tested at random against a semantics (0 WRONG), which is not a proof.
- The claim that 7d481e5d and 3f09b8bc keep the meaning is read, and supported by the runs above.

## 7. Open points

1. The hand-written translation (`ee_translate.ml`) and the marks are tested, not proved.
2. Memory: 5.1 GB for BPConProof against 4.0 GB.
3. `BY I(1)!L`, for a parametrised instance whose theorem is temporal: the cited fact has to be proved again and fails. Same in upstream; incomplete, not unsound.
4. EEIntro does not find a witness that is a conjunction inside a conjunction (`SF2.tla`; documented in the examples). A fix changes the verified checker.
5. SANY rejects the library module `BagsTheorems_proofs` (it uses `Seq` without extending `Sequences`). Upstream has the same defect; not changed.
6. tlapm stops provers with SIGHUP. Under `nohup` they stay alive and load the machine (upstream too).
7. The default parser drops a trailing identifier (section 4). Specifications should be parsed with SANY too.
8. A row of `ocaml-rest-report.md` section 11 still holds: hidden action definitions applied to a bound variable, and `DEFINE I == INSTANCE M` with `I!T`.

## 8. How to repeat

Scripts in `/home/user/ee-work/ind/merge`: `snap.sh` (freeze), `all.sh` (suites, library, examples), `all2.sh` (upstream examples, classification, Isabelle),
`all3.sh` (random tests, `dune runtest`), `all4.sh` (longer limits), `mem.sh` (time and memory). Logs in `logs/`.
The complete build used for `dune runtest` (`full/`) was deleted; it was a `git archive` with the built `deps/` of `/home/user/tlapm/_build`.
