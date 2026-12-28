> Copy of the working document `ind/tla-examples/REPORT.md`. Absolute paths were shortened, and the commit of the
> upstream binary `run-main` was corrected: it is 342a7440, not the merge base that the original named. The paths, the binaries `run-*` and
> the scripts that it names belong to the working directory, which is not in the repository.

# Both versions of tlapm on the public collection tlaplus/Examples

"Ours" is commit 2cd28190 (binary: run-merge-suite, built from 664fa195, same code). "Upstream" is
run-main (342a7440, unmodified). "Release" is the published build b02ff33d, the one the CI of the
collection downloads. Collection: commit 59fd4c8a. All paths are relative to
ind/tla-examples unless they are absolute.

## 1. Result

- 75 modules contain a proof (`BY` or `OBVIOUS`; the same 75 have a `proof` entry in the manifests).
  All 75 were run with both versions, the ones that the CI skips included.
- **Ours loses exactly one obligation that upstream proves: line 174, column 15 of
  `ewd998/EWD998_proof.tla`.** It is an incompleteness of ours, to fix. The published step is sound (section 3).
- That module is not in the CI (6 minutes, the CI stops at 5), and its proof does not pass with
  upstream either: 60 of 848 obligations fail there, 61 with ours.
- No published proof was found to depend on an unsound step that ours refuses.
- No crash with the default parser. With `--parser sany`, `LockHS` crashes in both versions (section 5).
- No module has a CPU ratio above 1.5 between the versions in a complete run (modules under 5 s are
  not counted: 0.1 s against 0.2 s means nothing). Ours uses up to a third more memory (section 7).

The provers have wall-clock limits and the machine was shared (load 5 to 35 on 4 cores), so a
comparison of results alone would prove little. The main evidence is a second comparison: the text
that each version sends to the provers (section 4), which does not depend on the load.

## 2. What the CI of the collection leaves out

Read in `src/.github/workflows/CI.yml`. All were run here all the same.

| Module | Why the CI leaves it out | Here |
|---|---|---|
| LoopInvariance/SumSequence | fails on Linux | same failure in both (line 176, 335/336) |
| Bakery-Boulangerie/Bakery | time | same 4 failures in both with the default parser |
| lamport_mutex/LamportMutex_proofs | time | 15-minute limit reached by both; complete runs of 40 minutes: same 30 failures in both, 756/786 |
| ewd998/EWD998_proof | 6 min in the manifest | section 3 |
| LoopInvariance/Quicksort | 10 min | same 3 failures in both |
| barriers/Barriers | 10 min | 950/950 in both |
| ewd998/EWD998PCal_proof | 10 min | 1180/1180 in both, one step omitted in the source |
| byzpaxos/BPConProof | 45 min | 1158/1158 in both |
| tcp/tcp_proof | 60 min | not completed by either (time or memory), no failure seen; section 7 |
| Paxos/Voting, PaxosHowToWinATuringAward/Voting, byzpaxos/PConProof, allocator/AllocatorImplementation_proof, MultiCarElevator/Elevator_proof | checked by the CI without `--strict`: steps without a proof | exit 11 in both, same counts |

The directories in `.ciignore` (submodules) are not in the clone and were not run.

## 3. The one regression: EWD998_proof, line 174

```
<3>1. B' = Sum(counter', Node)
  BY <2>1 DEF InitiateProbe, Inv, B
...
<3>. QED  BY <3>1, <3>3 DEF Inv        \* line 174
```

Rerun alone, `--toolbox 174 174`, both parsers: upstream and the release prove it; ours fails (SMT time-out,
Zenon and Isabelle find nothing). Log: `reductions/EWD998-174.log`.

**Cause.** The module defines `Sum(f, S) == FoldFunctionOnSet(+, 0, f, S)`. It passes the operator `+` to
an operator parameter. In `src/expr/e_substitutive.ml`, `leibniz_visitor#operator_args` (line 67) knows
nothing about an operator parameter (its level is `Unknown`) and answers "not Leibniz". So `Sum` is
taken as not Leibniz in `f` and `S`. The prime of `Sum(counter, Node)'` is then not moved to the
arguments, and `Sum(counter, Node)'` and `Sum(counter', Node)` reach the provers as two unrelated symbols.

**Is ours right to refuse? No.** `+` is a constant operator, so the two terms are equal. Refusing is needed
only when the operator that is passed is not Leibniz (for instance `LAMBDA u : u'`).
Upstream accepts the step because its analysis answers "Leibniz" here without looking at the operator.

**Reduction** (`reductions/OperatorArgument.tla`, log `reductions/results.log`):

```
Twice(op(_,_), a) == op(a, a)
Double(a) == Twice(+, a)
THEOREM Double(f') = Double(f)'  OBVIOUS      \* upstream, release: proved.  ours: failed (both parsers)
```

Workaround for a user: `BY DEF Double, Twice`, which all versions prove.

**A fix, tried here on a copy** (`poc/second-order-leibniz.patch`, nothing changed in the repository).
The analysis of a definition assumes that its operator parameters are Leibniz, and each application checks
that the operators passed really are. This is a prototype, not reviewed. In particular `is_leibniz_arg` tests only
`LAMBDA` arguments; it relies on its two callers for the named operators.

| Check of the prototype | Result | Log |
|---|---|---|
| Line 174 alone, both parsers | proved | `reductions/EWD998-174.log` |
| All of EWD998_proof | 844/848, 221 s of CPU (upstream 788/848, 1637 s; ours 787/848, 1101 s) | `out/long/` |
| Soundness suite of the repository | 425 of 425 as expected | `poc/soundness.log` |
| 22 false theorems with operator arguments | none proved; upstream and ours prove none either, so they do not tell the versions apart | `reductions/adversary/Adv1.tla`, `Adv2.tla` |
| The rest of the test suite, the rest of the collection | **not done** | |

The other 60 failures of EWD998_proof are common to both versions. The prototype proves 57 of the 61. For
those, the cause is again how operator arguments are handled. Upstream gives different symbols to
`Sum(counter, S)` with and without the prime, so `counter' = counter` is of no use (`reductions/FoldPrime.tla`:
three theorems that upstream, the release and ours all fail, and the prototype proves). The last 4 (lines 492, 586, 640,
712) fail in the three versions; of these, 492, 586 and 712 were also tried with the release and fail there.

## 4. What is sent to the provers

`inputs.sh` replaces the provers with programs that store their input and answer "not proved", then compares
per position, without regard to generated names. All 75 modules were compared (`inputs/default/*.txt`).
`tcp_proof` needs more memory than the machine has in one run, so it was finished in three parts
(`inputs/tcp-*`); all its inputs are the same. In 66 modules nothing differs. The others:

| Module | What differs | Effect on the results |
|---|---|---|
| ewd998/EWD998_proof | about 120 obligations, the cause of section 3 | one obligation lost |
| FiniteMonotonic/CRDT_proof | symbols that hide a subformula: fewer arguments, or the same in another order (237:11); at 325:13 ours hides `WF` and SMT proves it, upstream cannot send `WF` to SMT | none |
| byzpaxos/VoteProof | `WF` hidden in the Isabelle text; two symbols of upstream are one in ours, with the arguments in another order; parentheses | none |
| ewd840/EWD840_proof | 308:7: ours hides `WF`, also in the Zenon and Isabelle texts, so there is an SMT problem; upstream says "Unsupported expression" for SMT | none |
| byzpaxos/BPConProof | 1947:11, 2118:13: upstream has two symbols with the same definition for one set, ours has one | none |
| ewd998/EWD998PCal_proof | names of declarations only | none |
| lamport_mutex/LamportMutex_proofs | 567:9: name of a variable | none |
| MisraReachability/ReachabilityProofs | Isabelle text: parentheses | none |
| DiningPhilosophers/DiningPhilosophers_proof | Isabelle text of 288:1, 291:1, 448:3, 491:3: ours hides `SF`, upstream writes it out | none |

## 5. With `--parser sany`

Ours, 69 modules (log `logs/run-ours-sany.log`, table `out/ours-sany/table.tsv`). The counts are those of the
default parser, except:

- `locks_auxiliary_vars/LockHS`: internal error, `Operator "top" not found`, exit 3. **Upstream does
  the same** (`out/upstream-sany/`): not a regression. Reduction: `reductions/SanyInstance.tla`, which fails with the release too. An unnamed `INSTANCE M` fails when a
  definition of M uses another definition of M; with `I == INSTANCE M` it passes.
- `Boulanger` (1 obligation) and `Bakery` (4) pass with sany and fail with the default parser, where upstream fails on the same
  five. All the failures are time-outs of SMT, and they came back in a second run of ours (`out/again/`). For Bakery the inputs
  are the same with both parsers, and the SMT file of 327:5 is identical apart from comments. So the parser is not the
  cause there; the proofs are at the edge of the time limits. For Boulanger too, all the inputs are the same with both parsers
  (`check/boul/cmp.txt`).

Left out, because they take more than two minutes: LamportMutex, EWD998, Quicksort, Barriers, BPConProof, tcp. The CPU ratios against the default parser are not a regression measure.

## 6. Differences that were only load

- `PaxosCommit_proof`, 414:5: failed with ours at load 24 (all three provers timed out). The inputs are identical, and
  the rerun gives 443/443. First run kept in `out/under-load/`.
- `BPConProof` with ours: first run stopped at 15 minutes with 661 proved, at load 27 (kept in `out/under-load/`);
  the rerun gives 1158/1158 in 453 s, like upstream.
- `EWD998_proof` at 15 minutes shows a CPU ratio of 1.64, because the two runs were stopped at different places. Complete runs
  (`out/long/`, limit 90 minutes, not alone on the machine): 1637 s upstream, 1101 s ours, ratio 0.67.

## 7. Limits

- The reruns were made with one other tlapm of this task or other work on the machine; it was never idle. The input comparison
  makes up for that where the inputs are identical.
- `tcp_proof` was not completed with real provers. Upstream reached the 15-minute limit with 2670 of 4540 obligations proved, ours was
  killed by the system for lack of memory after 858 s with 2444 proved. Neither had a failure. The rest is known only through the identical inputs.
- **Memory: ours uses more.** On the same obligations of `tcp_proof` (the three parts), its peak is 10 to 12 % higher
  (for instance 2470 MB and 2709 MB). On the other large modules of the input comparison it is 4 to 33 % higher (BPConProof: 3521 MB and
  4675 MB). Upstream too was killed on `tcp_proof` in the input comparison, at 9.3 GB, so the growth is not new, but
  ours reaches the limit sooner. The cause is in section 10.
- With sany, the prover inputs were not compared.

## 7b. Second check

Done after the report, with the same binaries. Logs: `check/`.

- **Counts.** The tables of section 9 were computed again from `out/`: every line is the same. The 75 modules are exactly those
  where a search for `BY` or `OBVIOUS` finds something. The collection has no local change.
- **Sample.** CRDT_proof, EWD840_proof, LockHS, ReachabilityProofs, SumSequence, PaxosCommit_proof, VoteProof and Boulanger were run
  again with both versions: 2787 of 2789 in both, the same two failures (SumSequence 176, Boulanger 659), as in the first
  run (`check/out/`). Line 174 of EWD998_proof, both parsers: upstream proves it, ours does not (`check/out/ewd174/`).
- **Causes.** One or more examples of each kind of difference of section 4 were read. Corrected there: for DiningPhilosophers the
  difference is `SF` hidden by ours, not parentheses; the argument order in CRDT_proof and VoteProof, and the Zenon
  and Isabelle texts of EWD840_proof, were missing. For the 24 obligations of EWD998PCal_proof marked as different, the
  present `bin/cmprec.py` finds no difference: the `.txt` file is older than the last change of this script.
- **LockHS with SANY.** With `locks/sany-shim`, upstream and ours fail on the same 6 of 279 obligations. See `locks/README.md`.
- **`locks/`.** Run again with both parsers and `--strict`: all proved. One negative control was weak: `NegOneStep` changed only the
  count of inserted steps, and failed because a step of the proof still said 2. It is now changed everywhere and fails where
  Peterson would need the missing step. In `NegHarmless` the step that fails is now divided: only `l2` fails.
- **Not checked again:** the complete runs of EWD998_proof and LamportMutex, `tcp_proof`, the soundness suite with the prototype.

## 8. How to run it again on the final version

```
mkrun.sh <source tree> run-final     # builds; gives a <binary-dir>
cd ind/tla-examples
./inputs.sh run-main run-final final   # inputs, 1.8 h here, machine shared
./run.sh run-final final                                 # real provers, 1.7 h here
python3 bin/compare.py out/upstream out/final                               # add --md for the table
MODULES=$PWD/modules-sany.txt ./run.sh run-final final sany
python3 bin/compare.py out/ours-sany out/final-sany
echo specifications/ewd998/EWD998_proof.tla > one.txt
MODULES=one.txt LIMIT=5400 OUT=$PWD/out/long ./run.sh run-final final
python3 bin/compare.py out/long/upstream out/long/final                     # line 174 must be gone
```

- Both scripts continue where they stopped. `run.sh` runs a module again when the binary has changed or with `FORCE=1`;
  `inputs.sh` does not look at the binary, so use a new name for each version.
- Use `setsid`, not `nohup`: tlapm stops its provers with SIGHUP, which `nohup` makes them ignore.
- `tcp_proof` in parts: `RANGE="3379 4100" MODULES=... ./inputs.sh ... tcp-3379`, then `"4101 4900"`, `"4901 5700"`.
- A failure of a prover counts as a difference only if the module's inputs differ or if it comes back when run alone.
- Options of tlapm: `--strict --stretch 5 -I community`, as in the CI, plus `--threads 2 --toolbox 0 0`; 15 minutes per module.
  Exit codes: 0 all proved, 10 failed obligation, 11 step without a proof, 3 internal error.

## 9. All modules, default parser

Reference: upstream. New: ours. Logs: `out/upstream/<module>/log`, `out/ours/<module>/log`; each directory also has
`obligations.tsv` (every obligation) and `result.json` (time, memory, load, first error).

| Module | Proved, reference | Exit | Proved, new | Exit | CPU s, ref. | CPU s, new | Ratio | Difference |
|---|---|---|---|---|---|---|---|---|
| CigaretteSmokers/CigaretteSmokers_proof.tla | 243/243 | 0 | 243/243 | 0 | 11.6 | 11.4 | 0.98 | none |
| CoffeeCan/CoffeeCan_proof.tla | 119/119 | 0 | 119/119 | 0 | 1.3 | 1.3 | 1.00 | none |
| DieHard/DieHard_proof.tla | 89/89 | 0 | 89/89 | 0 | 0.8 | 0.8 | 1.00 | none |
| FiniteMonotonic/CRDT_proof.tla | 292/292 | 0 | 292/292 | 0 | 23.1 | 22.2 | 0.96 | none |
| KeyValueStore/KeyValueStore_proof.tla | 28/28 | 0 | 28/28 | 0 | 7.3 | 7.5 | 1.03 | none |
| LearnProofs/AddTwo.tla | 18/18 | 0 | 18/18 | 0 | 0.3 | 0.3 | 1.00 | none |
| LearnProofs/FindHighest.tla | 45/45 | 0 | 45/45 | 0 | 0.5 | 0.6 | 1.20 | none |
| LoopInvariance/BinarySearch.tla | 176/176 | 0 | 176/176 | 0 | 1.8 | 1.8 | 1.00 | none |
| Majority/MajorityProof.tla | 99/99 | 0 | 99/99 | 0 | 3.2 | 3.1 | 0.97 | none |
| MisraReachability/ParReachProofs.tla | 52/52 | 0 | 52/52 | 0 | 1.9 | 2.1 | 1.11 | none |
| MisraReachability/ReachabilityProofs.tla | 65/65 | 0 | 65/65 | 0 | 19.0 | 19.4 | 1.02 | none |
| MisraReachability/ReachableProofs.tla | 73/73 | 0 | 73/73 | 0 | 1.0 | 1.0 | 1.00 | none |
| MissionariesAndCannibals/MissionariesAndCannibals_proof.tla | 39/39 | 0 | 39/39 | 0 | 0.6 | 0.5 | 0.83 | none |
| MultiCarElevator/Elevator_proof.tla | 223/223 | 11 | 223/223 | 11 | 30.5 | 30.4 | 1.00 | none |
| Paxos/Consensus.tla | 25/25 | 0 | 25/25 | 0 | 0.8 | 0.7 | 0.87 | none |
| Paxos/Voting.tla | 7/7 | 11 | 7/7 | 11 | 0.9 | 0.8 | 0.89 | none |
| PaxosHowToWinATuringAward/Consensus.tla | 12/12 | 0 | 12/12 | 0 | 0.5 | 0.5 | 1.00 | none |
| PaxosHowToWinATuringAward/Voting.tla | 9/9 | 11 | 9/9 | 11 | 0.4 | 0.4 | 1.00 | none |
| PaxosHowToWinATuringAward/Voting_proof.tla | 119/119 | 0 | 119/119 | 0 | 5.2 | 4.2 | 0.81 | none |
| ReadersWriters/ReadersWriters_proof.tla | 193/193 | 0 | 193/193 | 0 | 8.2 | 7.9 | 0.96 | none |
| SpanningTree/SpanTree_proof.tla | 35/35 | 0 | 35/35 | 0 | 0.5 | 0.5 | 1.00 | none |
| SpecificationRefinement/good_proof.tla | 19/19 | 0 | 19/19 | 0 | 0.4 | 0.4 | 1.00 | none |
| SpecifyingSystems/AsynchronousInterface/AsynchInterface_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/AsynchronousInterface/Channel_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/CachingMemory/InternalMemory_proof.tla | 52/52 | 0 | 52/52 | 0 | 0.7 | 0.7 | 1.00 | none |
| SpecifyingSystems/Composing/Channel_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/Composing/HourClock_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.1 | 0.2 | 2.00 | none |
| SpecifyingSystems/Composing/InternalMemory_proof.tla | 52/52 | 0 | 52/52 | 0 | 0.7 | 0.7 | 1.00 | none |
| SpecifyingSystems/FIFO/Channel_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/FIFO/InnerFIFO_proof.tla | 22/22 | 0 | 22/22 | 0 | 0.4 | 0.4 | 1.00 | none |
| SpecifyingSystems/HourClock/HourClock_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/Liveness/HourClock_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/Liveness/InternalMemory_proof.tla | 52/52 | 0 | 52/52 | 0 | 0.7 | 0.7 | 1.00 | none |
| SpecifyingSystems/RealTime/HourClock_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| SpecifyingSystems/RealTime/InternalMemory_proof.tla | 52/52 | 0 | 52/52 | 0 | 0.7 | 0.7 | 1.00 | none |
| SpecifyingSystems/TLC/AlternatingBit_proof.tla | 44/44 | 0 | 44/44 | 0 | 21.6 | 22.0 | 1.02 | none |
| TeachingConcurrency/Simple.tla | 35/35 | 0 | 35/35 | 0 | 0.7 | 0.6 | 0.86 | none |
| TeachingConcurrency/SimpleRegular.tla | 37/37 | 0 | 37/37 | 0 | 0.9 | 1.0 | 1.11 | none |
| TeachingConcurrency/SimpleRegular_proof.tla | 52/52 | 0 | 52/52 | 0 | 0.6 | 0.6 | 1.00 | none |
| TeachingConcurrency/Simple_proof.tla | 22/22 | 0 | 22/22 | 0 | 0.4 | 0.6 | 1.50 | none |
| TwoPhase/TwoPhase.tla | 20/20 | 0 | 20/20 | 0 | 0.2 | 0.2 | 1.00 | none |
| TwoPhase/TwoPhase_proof.tla | 20/20 | 0 | 20/20 | 0 | 0.2 | 0.2 | 1.00 | none |
| allocator/SimpleAllocator_proof.tla | 94/94 | 0 | 94/94 | 0 | 1.0 | 1.1 | 1.10 | none |
| byihive/VoucherLifeCycle_proof.tla | 6/6 | 0 | 6/6 | 0 | 0.2 | 0.2 | 1.00 | none |
| byzpaxos/Consensus.tla | 31/31 | 0 | 31/31 | 0 | 0.9 | 0.9 | 1.00 | none |
| byzpaxos/PConProof.tla | 10/10 | 11 | 10/10 | 11 | 1.4 | 1.1 | 0.79 | none |
| ewd840/EWD840_proof.tla | 229/229 | 0 | 229/229 | 0 | 4.7 | 4.7 | 1.00 | none |
| ewd840/SyncTerminationDetection_proof.tla | 32/32 | 0 | 32/32 | 0 | 0.4 | 0.4 | 1.00 | none |
| ewd998/AsyncTerminationDetection_proof.tla | 33/33 | 0 | 33/33 | 0 | 0.4 | 0.5 | 1.25 | none |
| glowingRaccoon/clean_proof.tla | 129/129 | 0 | 129/129 | 0 | 1.2 | 1.3 | 1.08 | none |
| glowingRaccoon/stages_proof.tla | 43/43 | 0 | 43/43 | 0 | 0.7 | 0.7 | 1.00 | none |
| locks_auxiliary_vars/Lock.tla | 29/29 | 0 | 29/29 | 0 | 0.4 | 0.4 | 1.00 | none |
| locks_auxiliary_vars/Peterson.tla | 65/65 | 0 | 65/65 | 0 | 48.1 | 36.1 | 0.75 | none |
| spanning/spanning_proof.tla | 114/114 | 0 | 114/114 | 0 | 1.7 | 1.9 | 1.12 | none |
| sums_even/sums_even.tla | 21/21 | 0 | 21/21 | 0 | 0.3 | 0.3 | 1.00 | none |
| transaction_commit/TCommit_proof.tla | 16/16 | 0 | 16/16 | 0 | 0.3 | 0.3 | 1.00 | none |
| transaction_commit/TwoPhase_proof.tla | 67/67 | 0 | 67/67 | 0 | 1.8 | 1.8 | 1.00 | none |
| allocator/AllocatorImplementation_proof.tla | 195/195 | 11 | 195/195 | 11 | 42.8 | 39.7 | 0.93 | none |
| allocator/SchedulingAllocator_proof.tla | 288/288 | 0 | 288/288 | 0 | 34.7 | 33.5 | 0.97 | none |
| locks_auxiliary_vars/LockHS.tla | 279/279 | 0 | 279/279 | 0 | 48.9 | 48.3 | 0.99 | none |
| Bakery-Boulangerie/Boulanger.tla | 314/315 | 10 | 314/315 | 10 | 250.6 | 252.1 | 1.01 | none |
| LoopInvariance/SumSequence.tla | 335/336 | 10 | 335/336 | 10 | 45.1 | 31.7 | 0.70 | none |
| byzpaxos/VoteProof.tla | 830/830 | 0 | 830/830 | 0 | 60.6 | 60.7 | 1.00 | none |
| ewd687a/EWD687a_proof.tla | 433/433 | 0 | 433/433 | 0 | 53.9 | 48.0 | 0.89 | none |
| Bakery-Boulangerie/Bakery.tla | 184/188 | 10 | 184/188 | 10 | 287.5 | 284.5 | 0.99 | none |
| DiningPhilosophers/DiningPhilosophers_proof.tla | 611/611 | 0 | 611/611 | 0 | 25.4 | 21.2 | 0.83 | none |
| bcastByz/bcastByz.tla | 807/807 | 0 | 807/807 | 0 | 106.7 | 77.3 | 0.72 | none |
| lamport_mutex/LamportMutex_proofs.tla | 394/786 | timeout | 394/786 | timeout | 300.2 | 300.9 | 1.00 | time limit |
| transaction_commit/PaxosCommit_proof.tla | 443/443 | 0 | 443/443 | 0 | 107.3 | 116.9 | 1.09 | none |
| ewd998/EWD998_proof.tla | 241/848 | timeout | 244/848 | timeout | 258.8 | 423.2 | 1.64 | time limit; time |
| LoopInvariance/Quicksort.tla | 467/470 | 10 | 467/470 | 10 | 134.6 | 137.0 | 1.02 | none |
| barriers/Barriers.tla | 950/950 | 0 | 950/950 | 0 | 374.0 | 267.2 | 0.71 | none |
| ewd998/EWD998PCal_proof.tla | 1180/1180 | 11 | 1180/1180 | 11 | 64.0 | 71.0 | 1.11 | none |
| byzpaxos/BPConProof.tla | 1158/1158 | 0 | 1158/1158 | 0 | 483.4 | 380.7 | 0.79 | none |
| tcp/tcp_proof.tla | 2670/4540 | timeout | 2444/4540 | -9 | 921.8 | 706.1 | 0.77 | exit; time limit |

75 modules in both runs, 72 without a difference. Obligations proved: 15186 / 18064 and 14963 / 18064. CPU: 3813 s and 3500 s.

Complete runs with a longer limit (`out/long/`):

| Module | Proved, reference | Exit | Proved, new | Exit | CPU s, ref. | CPU s, new | Ratio | Difference |
|---|---|---|---|---|---|---|---|---|
| lamport_mutex/LamportMutex_proofs.tla | 756/786 | 10 | 756/786 | 10 | 1009.0 | 935.5 | 0.93 | none |
| ewd998/EWD998_proof.tla | 788/848 | 10 | 787/848 | 10 | 1636.7 | 1101.3 | 0.67 | not proved by the new one only: 174:15:174:17 |

2 modules in both runs, 1 without a difference. Obligations proved: 1544 / 1634 and 1543 / 1634. CPU: 2646 s and 2037 s.

## 10. After the fix (branch ee/ind-leibniz, commit ae5d6a72)

Binary: run-leibniz, built from ae5d6a72. Base of the branch: bec967bd (binary: ../audit/leibniz/run-base). The branch has the
precise Leibniz condition for operator parameters, and fingerprints that tell what a hidden definition is after the
expansions. The base is newer than the version of sections 1 to 9.

**EWD998_proof, complete, real provers** (`out/long/leibniz/`, `out/long/leibniz-sany/`):

| Version | Parser | Proved | CPU s |
|---|---|---|---|
| upstream | default | 788/848 | 1637 |
| ours of section 9 | default | 787/848 | 1101 |
| ee/ind-leibniz | default | 844/848 | 226 |
| ee/ind-leibniz | sany | 844/848 | 125 |

Line 174 is proved with both parsers. The 4 failures are 492, 586, 640 and 712, which upstream fails too. Nothing that upstream
proves is lost. The CPU times were measured under different loads.

**Prover inputs, base against branch**, default parser, all 75 modules (`inputs/leibniz-1`, `leibniz-2`, `leibniz-tcp-*`):

- 73 modules: every input is the same. `tcp_proof` was compared in five ranges of lines that together have its 4540 obligations.
- `EWD998_proof`: 116 SMT inputs, 118 of Isabelle and 123 of Zenon differ. This is the fix.
- `EWD998PCal_proof`: at 299:5 nothing is sent, because the result of 127:5 is used. The two obligations differ only in the name of
  a hidden definition (`NetworkOK`, `EWD998!Init`), so this is correct. With real provers: 1180/1180, as before (`out/leibniz/`).

So no other published proof of the collection is affected. This compares with the base, not with upstream; for upstream see section 4.
With sany, the inputs were not compared.

**Memory.** Peak in MB with recording provers, `--threads 1` (`../leibniz/mem/`):

| Module | upstream | branch | branch, annotation without the expression | branch, level cache never filled |
|---|---|---|---|---|
| locks_auxiliary_vars/LockHS | 155 | 196 to 198 | 171 | 46 |
| byzpaxos/VoteProof | 1091 | 1226 | 1131 | 84 |
| byzpaxos/BPConProof | 3842 | 5678 | 4998 | 201 |

- The base uses as much as the branch (BPConProof 5693 and 5646 MB in `inputs/leibniz-1/run`), so this fix is not the cause. BPConProof is now 48 %
  above upstream, more than the 33 % of section 7.
- **Cause, in both versions:** the cache of levels (`exprlevel_cache` in `src/expr/e_levels.ml`, commit 14bd9b31 of upstream). `newcache` puts a
  reference on the expressions of the module, and `set_cached_level` stores there the whole annotated context of the
  obligation. The module lives until the end, so the context of every finished obligation does too. Memory grows
  with the number of obligations done, about 3 MB for each of the 1158 of BPConProof with upstream. Measured: the last column.
  Read in the code, not measured: which references keep the contexts.
- **Why ours is higher:** each node of these contexts is larger. An annotation has a pair with the expression that it is about (commit
  2b9fcf45, needed for soundness), which also keeps older versions of the expression. Without this expression, 37 to 70 % of
  the difference goes away. The rest was not divided further.
- **Not changed.** The cache was added against an exponential computation. Without it these three modules take about the same CPU time
  (BPConProof 259 s and 255 s) and the counts are the same, but it can matter elsewhere. A safe change would be to empty the filled
  references after each obligation: the cache only stores what can be computed again. This was not tried.
