> Copy of the working document `ind/final/attack/real.md`. Absolute paths were shortened, and the commit of the
> upstream binary `run-main` was corrected: it is 342a7440, not the merge base that the original named. The paths, the binaries `run-*` and
> the scripts that it names belong to the working directory, which is not in the repository.

# Real specifications: what the frozen branch keeps, gains and loses

Branch: commit 0de92468, binary run-m4. Upstream: commit 342a7440, binary run-main.
"Both parsers" = the default parser and `--parser sany`. Raw files: real-specifications-0/ (name in the last column).
The machine was shared, so times are indications. The comparison of texts does not depend on the load.

**Result: no real obligation or proof is lost, and no false theorem was found.** Two tests of the branch fail in
`dune runtest` and pass upstream; both are defects of the tests, not of the prover.

## 1. Results

| Check | Upstream | Branch | Verdict | Files |
|---|---|---|---|---|
| Collection, `--noproving`, 430 files x 2 parsers | 24 files (default) and 73 (SANY) refused | accepted | no legal file lost; same number of obligations wherever both accept | all/r1.jsonl |
| same, text of the obligations | - | - | differences: section 2 | all/dd.py |
| tcp_proof, `--noproving`, 4540 obligations | killed (memory) on the whole file, both parsers | exit 0 | same count and same text, compared in 9 slices; SANY: order of declarations only | all/rtcp-*.jsonl |
| Upstream's tests, examples, library, plus community modules: 622 files x 2 parsers | - | - | 4 files are accepted only by upstream; SANY refuses all 4 | all/r2.jsonl |
| Inputs sent to the provers, 74 modules x 2 parsers | - | - | same verdict table; differences: section 2 | ex/rec-*.log |
| Provers, 73 modules, default | not run again | 72 finished: 11573 proved, 7 fail; LamportMutex over 20 min | the 7 failures exist upstream | ex/prove/ours |
| Provers, 73 modules, SANY | not run again | 72 finished: 11573 proved, 7 fail; LamportMutex over 20 min | same 7 failures | ex/prove/ours-sany |
| BPConProof, provers | - | 1158/1158 both parsers | ok | ex/prove/bp-ours* |
| AtomicBakery, AtomicBakeryWithoutSMT, provers, both parsers | 108/108, 471/471 | 108/108, 471/471 | same, same time | perf/bakery.txt |
| Fingerprints written by upstream, three older bases and three older builds, both parsers | - | 0 results read, file kept as .old | ok | fp/ |
| Cache of build f0b27d60, which proves FALSE (names_same_definition) | - | 0 reused, 3 of 3 fail | ok | fp/ |
| Old .xtla file | ignored without TLAPM_CACHE | same | with TLAPM_CACHE=gen or use: crash in both, so no version can write one | xtla/ |
| LSP tests, default parser | 24/24 | 24/24 | ok | lsp-*.log |
| LSP tests, SANY | 7/24 | 24/24 | gain | lsp-*.log |
| test/parser, 442 tests, default | 0 failures | **3 failures** | not the same as upstream: section 3, A | parser-*.log |
| test/parser, SANY (not in the CI) | 0 failures | **2 failures** | section 3, C | parser-*.log |
| Inline tests of src | 0 failures | **1 failure of 15** | section 3, B | unit-ours.log |
| test/cli, test/sany/equivalence | ok | ok | ok | cli-*, equiv-* |
| test/ocaml | - | ok, 0 wrong | ok | - |
| Isabelle: TLA_EE, TLA_EE_Checker, TLA_EE_Proofs, from nothing | - | built | ok; exported ee_checker.ml identical (md5 faf04da9...) | isa.log |
| lancer.sh, 8 false theorems, both parsers | proves the LAMBDA one, refuses 7 | refuses 8 | ok; the saved resultats.txt comes from an older build and is out of date | trous/ |

The 7 failures: EWD998_proof lines 492, 586, 640, 712 (each run alone with both versions: both fail) and Quicksort lines
115, 153, 571 (the same three in the earlier upstream table). LamportMutex_proofs stops at the limit in both versions;
the 8 failures seen before the limit fail upstream too (line 539 was run alone with both versions).

EWD998_proof line 174, a loss reported for an older build, is proved by this one with both parsers.

## 2. Differences of text

| Module | Difference |
|---|---|
| Majority, Reachability, Reachable, ReadersWriters, SchedulingAllocator, PaxosCommit, tcp (SANY) | only the place of declarations among the hypotheses |
| EWD998PCal, FoldsTheorems | upstream writes SetToBag_1, IsFiniteSet_1; the branch keeps the name |
| EWD840, EWD998 | a repeated hypothesis is not repeated; `$` in the name of the internal ENABLED wrapper |
| EWD998 (provers) | upstream hides Sum(pending, S) behind a new name H0; the branch sends Sum. Checked: 118 Zenon inputs of 118 are equal after this renaming |
| CRDT, VoteProof, DiningPhilosophers | symbols that hide a fairness formula: the branch does not give a variable such as `counter` as an argument, or gives the arguments in another order, and hides WF/SF in the Isabelle text too (examples read, not all) |
| LamportMutex line 567 | the name of a variable |
| BPConProof (2 inputs of Z3) | upstream defines the same set operator twice, the branch once |
| Quicksort, Elevator, bcastByz, DiningPhilosophers, VoteProof, EWD840, EWD998, EWD998PCal, AddTwo | the branch sends more inputs. Upstream gives two different positions the same fingerprint and sends one of them; checked by the fingerprints, except AddTwo by hand |
| EWD998 line 851, EWD840 line 308 | upstream's Z3 step stops ("Unsupported expression", temporal hypothesis) and a later prover is needed (Zenon for 308); the branch proves both with Z3 |
| SumSequence, EWD687a (SANY) | only unused declarations |

Six files in SpecifyingSystems/Standard (Naturals, Integers, ...) end with exit 0 upstream and exit 3 in the branch with SANY.
This is no loss: upstream ignores a file named like a standard module without a word (even a false theorem in it: 0
obligations, exit 0). The branch reads the file and then meets problem D.

The 4 files accepted only by upstream, default parser: ENABLEDrewrites_test (operator C defined twice),
instance_constant_level_stest, instance_constant_primed_definition_test, trailing_identifier_stest.

## 3. Problems

| | Problem | Upstream |
|---|---|---|
| A | test/parser: the tests "Invalid LOCAL Declaration of THEOREM / ASSUME / USE" fail. The branch now refuses these illegal texts, but `expect_parse_failure` in test/parser/parser_tests.ml still lists them. Remove the three names. | no |
| B | Inline test of src/backend/prep.ml, "indices: LAMBDA and quantifier": the result is equal (Expr.Eq) but has the extra property Subst.expanded_call, and the test compares properties. | no |
| C | test/parser with TLAPM_PARSER_BACKEND=sany: "Conjlist with INSTANCE in LET/IN" and "Disjlist ..." fail (the tree has no definition in the LET). | no |
| D | `--parser sany`: `R == INSTANCE P`, then `R!\leq(1, 2)`: Failure("Expr.Anon: 1EMPTY"), no place given. Same for \geq, \oplus, \ominus, \otimes, \oslash, \odot. The default parser is right. | yes |
| E | TLAPM_CACHE=gen or use: always Invalid_argument("output_value: functional value"). The option cannot work. | yes |

## 4. Time and memory, `--noproving`, whole file

| Module | Parser | Upstream cpu s / MB | Branch cpu s / MB |
|---|---|---|---|
| VoteProof | default | 28.9 / 1004 | 12.3 / 77 |
| VoteProof | SANY | 32.0 / 1034 | 16.1 / 161 |
| BPConProof | default | killed at 110.4 / 2068 | 75.1 / 181 |
| BPConProof | SANY | 208.1 / 3769 | 84.4 / 343 |
| EWD998_proof | default | 57.8 / 1732 | 23.1 / 92 |
| EWD998_proof | SANY | 62.8 / 1748 | 27.8 / 198 |
| EWD998PCal_proof | default | 25.9 / 1223 | 17.6 / 92 |
| EWD998PCal_proof | SANY | 28.2 / 1252 | 21.1 / 225 |
| LamportMutex_proofs | default | 15.8 / 689 | 8.1 / 69 |
| LamportMutex_proofs | SANY | 18.7 / 687 | 11.2 / 179 |
| Barriers | default | 37.7 / 1058 | 12.1 / 71 |
| Barriers | SANY | 26.6 / 1110 | 15.2 / 167 |
| EWD687a_proof | default | 20.7 / 710 | 10.0 / 62 |
| EWD687a_proof | SANY | 24.2 / 720 | 13.3 / 161 |
| bcastByz | default | 50.3 / 1858 | 17.1 / 93 |
| bcastByz | SANY | 52.4 / 1835 | 20.5 / 191 |
| LockHS | default | 4.8 / 211 | 3.1 / 43 |
| LockHS | SANY | refused, 2.7 / 150 | 5.9 / 143 |
| tcp_proof | default | killed at 127.8 / 3853 | 180.0 / 399 |
| AtomicBakery | default | 0.7 / 39 | 0.5 / 25 |
| AtomicBakery | SANY | 1.7 / 88 | 1.9 / 82 |
| AtomicBakeryWithoutSMT | default | 2.6 / 137 | 1.9 / 35 |
| AtomicBakeryWithoutSMT | SANY | 4.4 / 139 | 3.6 / 110 |
| VoteProof (repository copy) | default | 26.5 / 947 | 11.5 / 75 |
| VoteProof (repository copy) | SANY | 31.3 / 946 | 15.3 / 179 |
| BPConProof (repository copy) | default | killed at 168.1 / 3399 | 72.1 / 185 |
| BPConProof (repository copy) | SANY | killed at 176.5 / 3426 | 81.2 / 346 |

"killed": the machine had no memory left; the same run finished at another time for BPConProof with SANY (208 s, 3769 MB).

## 5. Not covered

- tcp_proof: no provers and no comparison of prover inputs.
- LamportMutex_proofs: provers only on the part reached in 20 minutes (about half); its prover inputs were compared in full.
- Upstream was not run again with provers on the whole collection; the older upstream table was used, and the failures of the
  branch were checked.
- The text comparison keeps at most 40 differences per module, so for EWD998PCal and FoldsTheorems only 40 were read.
- The text comparison of two obligations after renaming is textual; it does not check the meaning.
- `make test` as a whole and test/fast were not run here. Isabelle certification (-C) was not run on the collection.
- Modules refused by both versions (RECURSIVE, missing modules Apalache, TLCExt, Randomization) are not compared.
