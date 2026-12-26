# The library of auxiliary variables

Worktree `/home/user/wt/ind-lib`, branch `ee/ind-lib`, from a85e7cef. Not pushed.
Tags: [PROVED] checked by tlapm, relative to the two axioms and the four rules; [RUN] observed; [ARG] hand argument.
tlapm used: a snapshot of the integration (`run-integration2`, verified checker, pragmas EETrace and EEInsert) with the library of this branch.

## 0. For the other branches

**No soundness problem was found.** 58 false theorems attack the library through INSTANCE, 53 false theorems are the negative controls of the examples: tlapm refuses all of them with both parsers (sections 3 and 4).

**The branch needs ee/ind-ocaml**: `AuxKernel_proofs` uses `EETrace` and `EEInsert`, which are defined in the TLAPS.tla of that branch. I did not touch `library/TLAPS.tla`.

**One defect of completeness in the search of witnesses** [RUN], still there in the snapshot of 03:33: EEIntro does not recognize a witness that is a conjunction inside a conjunction (or a disjunction inside a disjunction). Example: `F(b) == [][x = 1 /\ b /\ x' = 2]_x`, fact `F(x = 1 /\ s = 0)`, goal `\EE b : F(b)`. Probably the fact is flattened and the instance of the body is not. Reproducer: `ind/library/tmp/for-ocaml/SF2.tla`, 4 of 14 obligations fail, 1 is expected (the last theorem). Way around, documented in the README of the examples: `<<a, b>> = <<u, v>>`.

**Changed outside of my files**: `.github/workflows/ci.yml` (three exclusions for the examples: negative controls, TLC models, the two slow Snap modules; one step that runs the new script `test/TOOLS/check_library_statements.py`).

## 1. The library [PROVED, both parsers]

| Module | Gives | Theorems |
|---|---|---|
| `AuxKernel` | overview; the two axioms TRACE and INSERT | `TraceExists`, `InsertExists` |
| `AuxHistory` | history variable | `HistoryExists` |
| `AuxProphecy` | one prediction | `ProphecyExists` |
| `AuxProphecyArray` | one prediction per index, arbitrary index set | `ProphecyExists` |
| `AuxStuttering` | countdown after a step, or before it | `AfterExists`, `BeforeExists` |
| `AuxStutterSet` | one step per element of a finite set | `StutterSetExists` |
| `AuxClock` | a variable that never stops; the same, at the pace of x | `ClockExists`, `PaceExists` |
| `AuxInsert` | general insertion, from which the two stuttering modules are derived | `StepsExist` |

- `X.tla` has the statements, `X_proofs.tla` the proofs, as in the rest of `library/`. A user who extends or instantiates a module proves nothing again. No `OMITTED`, no `AXIOM`; the two axioms are `BY EETrace` and `BY EEInsert` in `AuxKernel_proofs`.
- `test/TOOLS/check_library_statements.py` checks that each statement is the text that is proved, that no proof uses its own unproved statement, and that the modules are not circular (11 statements) [RUN]. This matters: tlapm itself does not compare `X.tla` with `X_proofs.tla`.
- 396 obligations. The old library had 1297: all tuple modules (T) are gone.
- Each header says when to use the module and contains a complete example. The examples are the modules of `1_first_steps`, copied by a script; so the text of the headers is proved.
- Each formula is cut into `...Init`, `...Next` and the whole, for PTL.

**Confirmed** [RUN]
- State functions as witnesses make the tuple modules useless: `BY H!HistoryExists, AAElim` proves `\EE h : H!History(<<x, y, z>>, h)` for any tuple.
- `EEIntro` for `\EE x, y` accepts a variable for one and an expression for the other. Exceptions: (a) the defect of section 0; (b) a variable that occurs in ENABLED (fairness) needs the form `ASSUME NEW VARIABLE y PROVE [](y = t) => F(y)`, correctly, because substitution is not valid there; (c) this second form must declare ALL bound variables, it cannot be mixed with the first. For (c) one introduces a variable equal to the expression first (`SnapStep2`, step <1>6: 3 lines).

**Not possible as theorems**: the laws of the quantifiers (monotonicity, `\/`, `/\`, exchange, renaming). A TLA+ theorem cannot be parameterized by a temporal formula: tlapm refuses the instance, correctly. They are proof patterns of 3 to 10 lines in `1_first_steps/QuantifierLaws.tla`, 125 obligations.

## 2. Examples

`examples/temporal_quantifiers`: `1_first_steps`, `2_hidden_variable`, `3_history`, `4_prophecy`, `5_stuttering`, `6_combined`, `7_machine_closure`, `negative_controls`, one `README.md`, one script `check.sh [--parser sany]` that checks everything, negative controls included. None of the four pragmas is left in examples, test and library (the text of `library/TLAPS.tla` excepted; ee/ind-ocaml removes it there).

New
- `QuizRefine`: history, prophecy and stuttering in one proof of 54 obligations; 104 lines, half of them comments. The search `search/nomap_quiz.py` tries the 8 combinations: a refinement mapping exists only with all three (numbers 1..3) [RUN]. Three negative controls.
- `SnapFair`: fairness for the second half of the snapshot, 111 obligations. If every read and every write of SnapLate ends, so it does in SnapSpec. The first half cannot have it: the simplified algorithm may never end a read.
- `QuantifierLaws`, `NegMisuse`, `NegQuiz`.

Deleted: `derived/` (HourDerived became `HourRefine`; MinMaxDerived(T), SendIntDerived, SendSetUndoDerived(T) were duplicates), all local copies of Aux modules and their generators, `HourEE`, `StutterPace`, `SendSetUndoGeneral` (its theorem is now proved without OMITTED), `NegArray` (now in NegUndo), `NegControls` (now NegMisuse; its case N3c and NT1 have no object any more).

machine_closure: no proof is longer after the conversion except by the INSTANCE lines; no theorem of the library was missing.

### Cost
| Module | Lines before | after | Obligations before | after | Time before (s) | after | after, SANY |
|---|---|---|---|---|---|---|---|
| ClockExample | new | 28 |  | 23 |  | 0 | 1 |
| HistoryExample | new | 30 |  | 16 |  | 1 | 1 |
| ProphecyArrayExample | new | 64 |  | 44 |  | 0 | 1 |
| ProphecyExample | new | 41 |  | 26 |  | 0 | 0 |
| QuantifierLaws | new | 112 |  | 125 |  | 1 | 1 |
| StutterSetExample | new | 40 |  | 33 |  | 0 | 2 |
| StutteringExample | new | 37 |  | 21 |  | 1 | 0 |
| AnyEnvironment | 69 | 69 | 48 | 48 | 0.5 | 0 | 1 |
| Chain | 14 | 14 | 10 | 10 | 1.1 | 0 | 2 |
| RefineFIFO | 101 | 101 | 103 | 103 | 4.1 | 2 | 2 |
| RingTwoStage | 192 | 192 | 194 | 194 | 12.6 | 7 | 8 |
| TwoStageFIFO | 115 | 115 | 110 | 110 | 7.0 | 4 | 5 |
| Visible | 74 | 74 | 81 | 81 | 3.7 | 2 | 3 |
| MinMaxProps | 110 | 110 | 102 | 102 | 3.4 | 2 | 3 |
| MinMaxRefine | 268 | 269 | 287 | 288 | 23.4 | 17 | 17 |
| QueueLog | 108 | 109 | 98 | 99 | 3.6 | 0 | 2 |
| QueueProps | 90 | 90 | 83 | 83 | 7.3 | 6 | 7 |
| LossyBatch | 73 | 73 | 44 | 49 | 0.9 | 0 | 0 |
| SendIntP | 95 | 91 | 82 | 84 | 5.9 | 1 | 1 |
| SendSetUndoRefine | 211 | 129 | 211 | 133 | 14.7 | 11 | 12 |
| ClockCountdown | 116 | 115 | 87 | 89 | 3.0 | 1 | 1 |
| HourRefine | 66 | 69 | 49 | 49 | 4.1 | 0 | 1 |
| CoinRefine | 94 | 90 | 64 | 64 | 5.2 | 0 | 1 |
| DiskProps | 69 | 69 | 54 | 54 | 11.8 | 7 | 8 |
| DiskRefine | 308 | 302 | 219 | 206 | 29.4 | 14 | 15 |
| MaxRefine | 126 | 122 | 73 | 67 | 6.3 | 1 | 1 |
| QuizRefine | new | 104 |  | 54 |  | 1 | 1 |
| SnapFair | new | 168 |  | 111 |  | 10 | 12 |
| SnapRefine | 63 | 63 | 32 | 32 | 60.9 | 11 | 12 |
| SnapStep1 | 449 | 449 | 477 | 477 | 118.7 | 46 | 47 |
| SnapStep2 | 393 | 408 | 442 | 458 | 430.0 | 54 | 55 |
| TicketRefine | 95 | 88 | 46 | 46 | 3.1 | 0 | 1 |
| CounterFair | 70 | 70 | 54 | 54 | 0.7 | 1 | 1 |
| CounterMC | 212 | 218 | 172 | 177 | 1.2 | 1 | 2 |
| CutPoint | 67 | 66 | 46 | 47 | 0.4 | 0 | 1 |
| FairMC | 243 | 248 | 161 | 164 | 1.3 | 1 | 1 |
| FairMC2 | 115 | 116 | 65 | 66 | 0.6 | 1 | 1 |
| FairSF2 | 158 | 156 | 82 | 83 | 1.1 | 1 | 2 |
| NotMachineClosed | 206 | 206 | 202 | 202 | 2.3 | 2 | 3 |
| ProdConsFair | 168 | 168 | 107 | 107 | 1.9 | 1 | 2 |
| ProdConsMC | 131 | 132 | 66 | 68 | 0.9 | 0 | 2 |
| ToggleSF | 126 | 126 | 79 | 79 | 1.7 | 1 | 2 |
| TwoCountersMC | 125 | 121 | 62 | 64 | 1.1 | 1 | 1 |
| total of the converted modules | 4920 | 4838 | 4092 | 4037 | 774 | 196 | |

Not a clean comparison of time: "before" is an older tlapm, "after" is the verified checker, the two parsers side by side, times rounded to a second, and the machine was shared in both cases. Compare the obligations.

**Final run** [RUN], on commit 951d49b8: 8 library modules and 56 modules of examples, default and SANY, everything as expected at the first attempt.
An earlier complete run, at a load of 50 to 60, had four modules with 1 or 2 failed obligations with the default parser (`RingTwoStage`, `DiskProps`, `DiskRefine`, `SnapFair`) and one with SANY (`DiskProps`). The same files were proved as soon as the load was gone, so I take these for timeouts; I did not look at each obligation. On a slow machine use `--stretch`.
Part of that load came from provers (zenon, z3) that continue to run after their tlapm has ended; I found 17 from my runs. tlapm sends them SIGHUP (`src/system.ml`, `unix_kill`); I did not establish why they survive.

## 3. Tests

Deleted, 39 soundness tests `tquant_history_*`, `tquant_pace_*`, `tquant_prophecy_*`, `tquant_clock_*`: they attacked the shapes accepted by the four pragmas. Each false theorem is now attacked through the library:

| Test | False theorems |
|---|---|
| `auxlib_history_test` | 19: update that reads the future, that has no solution, that constrains x, h' of the wrong step, ... |
| `auxlib_prophecy_test` | 7: empty set, impossible value, prediction kept after its use, ... |
| `auxlib_stuttering_test` | 20: count not in Nat, infinite set, clock without stuttering, clock that forces x, ... |
| `auxlib_variables_test` | 12: capture by the substitution, the same variable twice, tuples whose components are not variables, ... |
| `auxlib_level_*_test` (7), `auxlib_level_parameter_stest` | operators that are not constant, that use primes, state functions, ENABLED, LET, DEFINE, a nested instance: refused at the INSTANCE by both parsers |

Exactly one obligation fails for each false theorem, both parsers [RUN].
Deleted without replacement, because they tested the refusal of a shape by a removed pragma: `EEHistory_refused_test`, `EEPace_refused_test`, `EEProphecy_refused_test`, `EEHistory_refused_level_test`. `EEHistory_test`, `EEHistory_forms_test`, `EEClock_test`, `EEPace_test`, `EEProphecy_test` are replaced by `AuxLibrary_test` (140 obligations). The other tests that used the pragmas were converted.

**Runs with the scripts of the repository**, on a copy of my tests [RUN], default / SANY:
- `do_tests` on `soundness_tests/{auxlib,tquant,instance_all_pragmas}_*_test`: 13 of 13 / 13 of 13.
- `do_soundness_tests` on 124 `*_stest`: all as expected; with SANY, 15 of them are rejected by the parser with the message that the test declares.
- `do_tests` on `fast/temporal_quant`: 27 of 32 / 28 of 32. The failures are `AAElim_implication_refused`, `AA_refused`, `EEElim_refused`, `EEIntro_refused` and (default only) `Witness_message`: they expect the messages of the old checker. The versions of these five files in ee/ind-ocaml pass (default parser; not run with SANY).
- `tquant_check_reasons.sh` (default parser): with the `tquant_reasons.txt` of this branch 24 tests fail for a reason other than the listed one, because the messages of the verified checker are different. In the merge with ee/ind-ocaml this file conflicts; `ind/library/tmp/for-ocaml/tquant_reasons.txt` is a merged version, with which all 98 tests give the listed reason.
- The rest of the test suite of tlapm was not run.

## 4. Negative controls
Failed obligations / all obligations in the final run, the same with both parsers. The number of failures is the number of theorems of the module.

| Module | Failed |
|---|---|
| NegCoin | 4/24 |
| NegDisk | 5/12 |
| NegHour | 1/25 |
| NegMax | 4/14 |
| NegMinMax | 5/29 |
| NegMisuse | 4/60 |
| NegQueue | 13/89 |
| NegQuiz | 3/3 |
| NegSnap | 4/8 |
| NegSnapScan | 2/6 |
| NegStutterSet | 2/21 |
| NegTicket | 4/13 |
| NegUndo | 2/37 |

That the theorems are false is a hand argument [ARG], given in the header of each module; for the mappings without one of the variables it is also the result of the exhaustive searches [RUN].

## 5. Limits

- Everything is relative to the two axioms, whose validity is proved elsewhere (Isabelle, other branch).
- The snapshot has fairness for its second half only.
- That each variable is necessary is checked for small instances, and for the variables used, not for all imaginable ones. For the history variable of the first half of the snapshot it is an argument.
- A theorem about a variable that is itself under `NEW c \in S` (non constant domain) or under a temporal assumption gives facts that PTL uses only at the present moment. The README explains the order of the steps that avoids it. It is a limit of PTL in tlapm, older than this work.
- A PTL step uses a lemma `ASSUME NEW VARIABLE h ...` only for a variable of the same name.
