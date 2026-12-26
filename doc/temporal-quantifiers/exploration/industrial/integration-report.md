# Integration of the verified checker in tlapm

Worktree /home/user/wt/ind-ocaml, branch ee/ind-ocaml, from a85e7cef.
Marks: [PROVED] in Isabelle, [RUN] observed, [ARG] hand argument, [READ] from the code.

## 1. Result

- The pragmas EEIntro, EEElim, AAIntro, AAElim and the two new ones, EETrace and EEInsert, are decided by the checker generated from Isabelle. tlapm translates the obligation, searches the witnesses (untrusted) and asks `Ee_checker.check` [RUN].
- **No false step that the rules accept was found.** One gap in the justification was found in my own translation and closed (4501bc76, section 3).
- The new code accepts everything the old code accepted, and 4 more obligations of the refusal tests, all true (section 4).
- The four auxiliary pragmas still work until the last commit, aa7bcf4f, which deletes them with the old rule code (1987 lines).
- The library and the examples of branch ee/ind-lib are proved with these rules (section 6).

**Trusted now** [READ]: `ee_translate.ml` (578 lines with comments), the marks of proved facts (`e_provenance.ml`, 99), the generated `ee_checker.ml` (Isabelle's kernel and code generator), OCaml, and the parts of tlapm that build the obligation. Search, printer and messages have no influence on an acceptance: `e_tquant.ml` returns `Accepted` only after `C.check`.

## 2. Commits

| Commit | Content |
|---|---|
| d5c7a33b | the generated `ee_checker.ml` in src, `export.sh --check`, `dune build @verified` |
| 148fe535 | the six pragmas decided by the checker; translation, search, printer, messages in `src/expr/temporal_quantifiers/`; verdict in the fingerprint, magic number 20261229 |
| a4d196e1, 1aca4a82 | tests of the translation on random obligations |
| 78dfc067 | table tests; the message for a witness that is an action no longer blames ENABLED |
| 8fdfc25a | the prototype deleted |
| 4501bc76 | unknown assumptions have their own parameter |
| aa7bcf4f | the four auxiliary pragmas and their rule code deleted |

The tests and examples that use EEHistory, EEClock, EEPace, EEProphecy fail after aa7bcf4f, on purpose: branch ee/ind-lib converts them. Until then, stop at the commit before it. In `test/`, 19 files of temporal_quant and 43 of soundness_tests use these pragmas; I changed none of them for the deletion. Some also test other things and should be converted, not deleted: Fingerprint, Illformed_refused, Limitations, OperatorArgument, ReservedName_DEF, TooLarge_refused, `instance_all_pragmas_test`.

## 3. The translation

`Ee_translate.view` returns exactly one `content` for each hypothesis: `Nothing`, `Assumption`, `Unknown_assumption`, `Proved` or `Omitted`. The last two carry a value of the abstract type `E_provenance.proved`, which only a hypothesis marked as derived can give; so an assumption cannot be omitted by mistake, the code would not type.

| Point | What the code does |
|---|---|
| hidden definitions | unfolded, whatever their visibility |
| hidden assumption, domain of NEW c \in S | sent, with a mark that says whether it is usable |
| assumption that is not understood | sent as an arbitrary formula (temporal parameter); then no fact that declares variables is sent |
| unfolding failure (recursive operator, name of a wrapper, wrong arity) | refusal |
| Unprimable (mark of a WITNESS step) | accepted on a constant only, refused otherwise |
| nested ASSUME / PROVE | constants only: \A and =>; ASSUME .., NEW VARIABLE .. in a proved fact has its own form |
| NEW Op(_), declared constants | symbol with the position in the context and the name: two declarations with the same name differ |
| strings, numbers, decimals | three kinds of symbols; the parts of a name are quoted, so names are injective [ARG; RUN on about 1000 symbols] |
| records | the labels, in their order, are in the symbol: two orders give two symbols (incomplete, not unsound) |
| \E <<a, b>> \in S and other tuple declarations | refused |
| ENABLED of an instantiated module | \E of a constant list and ENABLED, if no prime of an argument is left in it; refused otherwise |
| \cdot | refused in a goal; as an assumption it is unknown |
| any other constructor | listed, refused. No wildcard on expressions or builtins |

**Found while reviewing** [READ, RUN]: for `NEW STATE s \in S` with an S that has no translation, the parameter s and the unknown formula had the same number. In the theorem a number has one meaning, so it said nothing about such an obligation. The formula is marked not usable, so no false step was accepted [ARG]. Now the numbers of unknown formulas start after those of the context; a table test fixes this.

**Points for a reviewer** [ARG]: (1) a fact with time `Always` is translated as its formula alone, because the formula, when it is true, stays true; (2) nested conjunctions are flattened also when the operands are not Boolean; (3) an integer literal is known by its digits, so 01 and 1 differ (incomplete only).

## 4. Old and new rules side by side [RUN]

Each obligation was given to both, with stubs for the other provers.

| Material | accepted by both | refused by both | accepted only by the new one | refused only by the new one |
|---|---|---|---|---|
| test/fast/temporal_quant, default parser | 93 | 17 | 4 | 0 |
| the same, SANY | 67 | (same 4 differences) | 4 | 0 |
| the `tquant_*` soundness tests, default | 11 | 91 (one: search given up) | 0 | 0 |
| the same, SANY | no acceptance differs | | 0 | 0 |
| examples: combined | 232 + 18 (Snap*) | 0 | 0 | 0 |
| examples: hidden_variable, history_variable, machine_closure, prophecy_stuttering | 196 | 3 | 0 | 0 |

The four differences: (1) AAElim uses a fact that follows from implications by modus ponens; (2, 3) a witness is a constant or a state function; (4) the goal of EEElim is TRUE and is itself a proved fact. The four tests were changed to steps that are false or still refused. Longest check: 0.025 s. With SANY, `combined` gave 226 accepted by both; its three Snap files ran with the default parser only.

## 5. Tests of the translation

`test/ocaml/translation_test.ml`, with a second evaluator (`terms.ml`) written from the comments of `Syntax.thy`. The two evaluators share the model, the list of worlds, and the functions on values. The meaning of a symbol is found again from its name. The same author wrote the translation and both evaluators' additions: a common misreading of TLA+ would not show.

- **Same value**: random obligations with \EE, \AA, nested sequents, domains, Ditto, LET, LAMBDA, declared operators, parameters, tuples, records, EXCEPT, CASE, WF, SF, hidden assumptions, proved facts; hypothesis by hypothesis, and the goal. 0 wrong in 100,000 random obligations with four seeds (about 8% refused, most for \cdot) and 5,000 short temporal formulas [RUN].
- **Soundness**: (a) random formulas and state-function witnesses for EEIntro and AAElim, with captures by ENABLED, about 78,000 accepted in two long runs; (b) all combinations of short lists of assumptions, bodies and goals for EEElim, AAIntro, EEIntro, 6,654 accepted. 0 false [RUN]. Here \EE is evaluated on behaviors of at most two states, repeated or not, with values in {FALSE, TRUE}: a false acceptance that needs a longer behavior is not seen. EETrace and EEInsert are not evaluated: their soundness is [PROVED] only.
- `INSTANCE` is not generated in the obligations themselves: tlapm expands it before the rules see it; `property_test.ml` tests that expansion.
- `tquant_test.ml`: 146 table tests: one per constructor, one per refusal, verdicts with the text of the messages.

**Mutations** [RUN]: 47 bugs put in on purpose, one at a time (40 in the translation, 7 in the checker), with `/home/user/ee-work/ind/integration/mutate.py`.

| | found |
|---|---|
| random tests and soundness tests | 43 of 47 |
| table tests | 40 of 47 |
| at least one of them | 47 of 47 |

The four that the random tests miss are refusals that are left out: Unprimable on a state function, a prime left in the ENABLED of an instantiated module, \cdot of an instantiated module, and (checker) a witness that is an action. Such expressions are not generated; only the tables cover them. The first version of the random tests (1,000 cases) missed 9 of the first 40 (among them WF and SF exchanged): the generator of short temporal formulas was added for this reason. I chose the mutations, so 47 of 47 measures these bugs, not all bugs.

## 6. Runs

All [RUN]. "Before" is a state with the four auxiliary pragmas (78dfc067), "last" is aa7bcf4f. For "last", the files that use a deleted pragma were left out.

| Run | default parser | SANY |
|---|---|---|
| before: test/fast/temporal_quant | 43 of 43 | 43 of 43 |
| before: `do_soundness_tests`, 136 files `tquant_*_stest` | pass | pass |
| before: reasons of the refusals (`tquant_check_reasons.sh`) | 136 of 136 | 126 ok; SANY itself rejects the 10 others |
| last: test/fast/temporal_quant | 24 of 24 | 24 of 24 |
| last: reasons | 95 of 95 | 85 ok; the same 10 |
| `Aux*_proofs` of ee/ind-lib, 396 obligations (default parser: just before 4501bc76; SANY: last) | all proved | all proved |
| examples of ee/ind-lib, directories 1 to 7 (run just before 4501bc76, without the four pragmas) | all proved | not run |
| last: negative controls of ee/ind-lib | 13 files, 53 false theorems: exactly 53 obligations fail; the count per file is as expected | not run |
| before: the whole test/fast, 266 files | 266 of 266 | not run |

- **`dune runtest` does not pass as such in this worktree**, because its `_build` has no provers and no community modules (they are downloaded and built by `deps/`). At the last commit: `dune build @src/runtest-tlapm_lib @lsp/test/runtest @test/ocaml/runtest` passes. `src/tlapm.t` and 2 inline tests of `lsp/lib` fail there with "zenon not found" and "Unknown module FiniteSets". The same tests, run by hand with the provers and the library of the main build, pass (the 2 commands of `tlapm.t`; the inline test runner, exit 0).
- The fast and soundness suites of `dune runtest` were run through their scripts, as in the table. The soundness tests that are not `tquant_*` were not run.
- `export.sh --check`: the committed `ee_checker.ml` is what Isabelle generates. Without Isabelle the check says so and succeeds; no continuous integration runs it.
- The reasons script was written for the default parser; the 10 files are rejected by SANY for their form (level of `[]`, name declared twice, CASE and TAKE for a temporal goal).

## 7. Not done, open points

- A plain `dune runtest` in a complete build (with `deps/`) remains to be run, after the merge.
- **The translation is tested, not proved.** So are the marks of proved facts.
- `\cdot` and tuple declarations are refused; records with the same fields in another order are not recognised as equal.
- Between 148fe535 and the last commit, the old unit tests of EEPace, EEHistory and EEClock (inside `e_tquant.ml`) are gone; their `.tla` tests still run.
- Merging [RUN, `git merge-tree`]: conflicts in `test/ocaml/dune` with ee/ind-rest and in `test/soundness_tests/tquant_reasons.txt` with ee/ind-lib; none with ee/ind-isa. I did not build a merged tree. ee/ind-rest changes `Unprimable` and the provenance marks, which the translation reads: run `dune build @test/ocaml/runtest` after the merge.
- **Provers left running** [RUN]: in the long runs, about 36 z3, zenon and Isabelle processes stayed after their tlapm had ended, and slowed the machine. I stopped mine. `System.kill_tree` ignores all its errors, which may be the cause [READ]; I did not look further. It is not code of this branch.
- `verified/temporal_quantifiers/REPORT-checker.md` still tells the story of the prototype; I changed only paths and dead references.
- `examples/temporal_quantifiers/README.md` names the deleted pragmas; branch ee/ind-lib has the new text.
