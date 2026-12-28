> Copy of the working document `ind/examples/REPORT.md`. Absolute paths were shortened, nothing else was changed. The paths, the binaries `run-*` and
> the scripts that it names belong to the working directory, which is not in the repository.

# Examples with several auxiliary variables in one refinement

Tags: [RUN] observed; [PROVED] checked by tlapm (rule checker, SMT, Zenon, Isabelle, LS4), always relative to the two axioms of `AuxKernel.tla` and to the rules EEIntro, EEElim, AAIntro, AAElim; [ARG] hand argument; [READ] from a text.
tlapm: `run-int/tlapm --cleanfp --toolbox 0 0 --threads 2`, default parser and `--parser sany`. The two `OMITTED` of `AuxKernel.tla` are the only ones; there is no `AXIOM` [RUN, text search].

## 1. Result

All four requested examples are proved, with both parsers. Every example has negative controls, a TLC check and an exhaustive search which shows that no auxiliary variable can be dropped (for finite instances; for the history variable of example 3 there is only an argument, see section 3).

| # | Theorem (main module) | Auxiliary variables | Properties |
|---|---|---|---|
| 1 | a maximum server that keeps one number implements one that keeps the set of all numbers (`MaxRefine`) | history + stuttering | safety |
| 2a | a ticket dispenser that draws a number when it prints implements one that draws it in advance and keeps all used numbers (`TicketRefine`) | history + prophecy | safety |
| 2b | a coin whose side is chosen when it is shown **is equivalent to** a coin that lands before (`CoinRefine`) | prophecy + stuttering | safety, both directions |
| 3 | the simplified snapshot algorithm of Afek et al. is linearizable (`SnapRefine`) | history, then prophecy array, then stuttering | safety |
| 4 | a register on two disks, with disk failure and crashes, implements a crash-safe register (`DiskRefine`, `DiskProps`) | prophecy + stuttering | safety **and fairness**; one safety and one liveness property transferred |

No false theorem was proved by tlapm during this work.

**What is missing, plainly**
- Example 3 is about safety only, as in the paper: the simplified algorithm may never end a read. The papers also state `Spec_NL => Spec_L` with fairness for the second half; this is not done here.
- Example 4 has no history variable. Only example 3 has the three kinds in one chain.
- The converse (equivalence) is proved for 2b only.
- The validity of the two axioms is the subject of part V, not of this work.

## 2. Files

    MaxLow, MaxHigh, MaxRefine                          example 1
    TicketLow, TicketHigh, TicketRefine                 example 2a
    CoinLow, CoinHigh, CoinRefine                       example 2b
    SnapAlgo, SnapLate, SnapSpec                        example 3: algorithm, intermediate, specification
    SnapStep1 (history), SnapStep2 (prophecy array, stuttering), SnapRefine (composition)
    DiskLow, DiskHigh, DiskRefine, DiskProps            example 4
    Neg*.tla                                            negative controls
    Aux*.tla                                            library: copy of kernel/lib, plus four new modules (section 6)
    Functions.tla, Folds.tla                            copies: FiniteSetTheorems needs them, the library of run-int lacks them
    refmap.py, nomap_*.py                               exhaustive search for refinement mappings
    tlc/*.tla, *.cfg, run.sh                            TLC checks:  tlc/run.sh SnapATLC
    t.sh [-s] File.tla                                  one module (R="first last" restricts to a line range)
    run_all.sh [-s]                                     all modules; results in results.txt, results.sany.txt

The header of each main module says what is hidden, why no refinement mapping exists without the auxiliary variables, and what each of them remembers or predicts. Read `MaxRefine.tla` first.

## 3. How we know that every variable is needed

For a finite instance, `refmap.py` searches ALL functions from the reachable states of the implementation (with a given choice of auxiliary variables) to the hidden variables of the specification. The search is complete [RUN]:

| Example | none | only the first | only the second | both |
|---|---|---|---|---|
| 1 (history, stuttering), 3 numbers | none | none | none | **exists** |
| 2a (history, prophecy), 4 tickets | none | none | none | **exists** |
| 2b (prophecy, stuttering), 2 sides | none | none | none | **exists** |
| 3, second half (prophecy, stuttering), 1 and 2 readers | none | none | none | **exists** |
| 4 (prophecy, stuttering), 2 values | none | none | none | **exists** |

Limits. "Only the first" means: with the auxiliary variable used in the proof, not with every imaginable one. In particular a *stuttering count* may itself depend on the future (`StutterBefore`) and then carries a prediction. Fairness is not part of the search. For the first half of example 3 the need for a history is an argument, not a search: `seen` contains values that were overwritten and that nobody read [ARG].

### TLC, with the auxiliary variables written as ordinary variables [RUN]

| Model | Instance | Distinct states | Result |
|---|---|---|---|
| MaxTLC | 4 numbers | 144 | refinement holds |
| TicketTLC | 5 tickets | 315 | refinement holds |
| CoinTLC | 3 sides | 18 | refinement holds |
| SnapATLC | 1 reader, 2 writers, 2 values, at most 2 writes per writer | 93064 | refinement and the invariant of the proof hold |
| SnapBTLC | 2 readers, 1 writer, 2 values, at most 3 values seen | 5020 | refinement holds |
| DiskTLC | 3 values | 900 | refinement with fairness, invariant and both properties hold |

The models of examples 3 and 4 were checked before the proofs were written. For examples 1, 2a and 2b TLC came after the proof.

## 4. The examples

**1. MaxRefine.** The hidden set `seen` depends on the past: after 3, 5 and after 4, 5 the server is in the same state. The step `Store` has no counterpart. `h` remembers the numbers, `s` inserts one step after each request. The subtle point is that `h` must be updated at the *answer*, one step after `seen`: with an update at the request, the old value of `seen` could not be recovered during the inserted step (control `EarlyHistory`).

**2a. TicketRefine.** `used` depends on the past, `next` on the future. Lesson: *a prediction that is never used can be wrong*. If the dispenser stops, `p` may be a ticket already used, which the specification forbids; the mapping corrects it (`IF p > last THEN p ELSE last + 1`). Without the correction the theorem fails (control `NoCorrection`).

**2b. CoinRefine.** The smallest case where a step is missing *and* its value is not known.

**3. SnapRefine.** The chain of section 6 of "Auxiliary Variables in TLA+".
- *Not scaled down:* arbitrary sets of readers, writers and values, unbounded numbers of writes, one register read per step, one stuttering step per linearized read.
- *Changed:* `interface` is split into `rd` and `wr`; the special values are constants with an assumption instead of `CHOOSE`; a register not yet scanned holds `NotRead` instead of being outside the domain; the specification is written out instead of being an instance of a generic linearizability module.
- *History.* The paper stores the memory values. The proof stores the values **with the write numbers**; the inductive invariant needs them ("the pair found by scan 1 is at most as recent as the memory at moment c, which is at most as recent as the pair found by scan 2"). In the paper the refinement was checked by TLC, about 10 hours for 2 readers and 2 writers [READ]; here it is proved for all sizes.
- *Prophecy and stuttering.* The paper distinguishes two actions after which steps are inserted, and records the action in `s`. Here one definition covers both: a read must be linearized when its value becomes known, `Known(seen, p, i) == seen[i] # << >> /\ p[i] =< Len(seen[i])`. The stuttering variable is the set of readers for which this has just become true.
- `Readers` may be infinite: the set handed out at each step is finite because finitely many reads are in progress.

**4. DiskRefine.** Not from the papers. A write goes to disk 1, then to disk 2, then is acknowledged; disk 1 can break silently; a crash can interrupt anything; the repair copies disk 1 to disk 2 if disk 1 works. The specification is strict: at a crash, a pending write has taken effect or it never will. If the crash falls between the two copies, the answer is decided *later*, by whether disk 1 survives until the repair. `p` predicts this. A write needs no inserted step (`Copy1` or `Copy2` is the linearization point, according to `p`); a read needs one.
`DiskProps` proves for the specification, and transfers to the disks: an acknowledged write returns its argument and a read returns the value the user knows, as long as there was no crash; the system is idle again and again. The transfer is one PTL step; the proofs never mention a disk.

## 5. Cost

| Module | Lines (of which not comment or blank) | Obligations | Rule steps |
|---|---|---|---|
| MaxRefine | 126 (86) | 73 | 6 |
| TicketRefine | 95 (71) | 46 | 6 |
| CoinRefine | 94 (68) | 64 | 6 |
| SnapStep1 | 449 (405) | 477 | 4 |
| SnapStep2 | 393 (346) | 442 | 8 |
| SnapRefine | 63 (35) | 32 | 6 |
| DiskRefine | 308 (256) | 219 | 8 |
| DiskProps | 69 (52) | 54 | 1 |

Total for the examples: 1407 obligations, all proved with both parsers in the last complete run (`results.txt`, `results.sany.txt`); the library, old and new modules together, adds 1297 [RUN]. Running time with the default parser: 1 to 6 s for examples 1 and 2, 61, 199 and 42 s for the three modules of example 3, 35 and 14 s for example 4. The machine was loaded by other jobs, so these times are upper bounds. Rule steps are counted by a text search in the `BY` clauses.

Three observations.
- **The auxiliary variables are cheap; the refinement is not.** Existence lemmas and quantifier steps take 25 to 60 lines in examples 1, 2 and 4. They take 125 lines in `SnapStep2`, because the premises of the library theorems (a prediction is possible, the set of tasks is finite) need an invariant of SnapLate. The rest, more than 80 % of the snapshot proof, is the invariant and the step proof that any refinement needs.
- **No intermediate specification is written.** In the papers, each auxiliary variable gives a new specification (SpecH, SpecP, SpecPS). Here the library says that the variable exists for any behavior of the visible or concrete variables, and the refinement lemma takes all of them as hypotheses. The order in which they are introduced matters only when one is defined from another (in example 3, `q` depends on `p`).
- **One flat proof shape is enough.** The main theorem always has the same flat shape, which reads like the informal argument:

      <1>1. SUFFICES ASSUME NEW VARIABLE m, Low(m)!Spec PROVE G    BY EEElim
      <1>2. SUFFICES ASSUME NEW VARIABLE h, H!Hist(vis, h) PROVE G BY HistoryExists, EEElim
      <1>3. SUFFICES ASSUME NEW VARIABLE s, S!CountDown(vis, s) PROVE G BY StutterExists, EEElim
      <1>4. ASSUME NEW VARIABLE a, NEW VARIABLE b
            PROVE [](a = abar) /\ [](b = bbar) => High(a, b)!Spec  BY <1>1, <1>2, <1>3, Refinement, PTL
      <1>. QED BY <1>4, EEIntro

### Negative controls [RUN]

Every theorem of the `Neg` modules is false, and exactly one obligation per theorem fails, with both parsers.

| Module | False theorems |
|---|---|
| NegMax (4) | history only; stuttering only; history updated too early; a count that starts at -1 |
| NegTicket (4) | prediction not corrected; no history; no prophecy; prediction in too small a set |
| NegCoin (4) | prophecy only; stuttering only; prediction for the wrong step; false converse |
| NegSnap (4) | reads linearized by the write itself; all pending reads in one step; no prediction, first value; no prediction, last value |
| NegSnapScan (2) | one scan is enough; scans compared without the write numbers |
| NegDisk (5) | register = disk 1; register = disk 2; no stuttering; liveness without fairness; durability across a crash |
| NegStutterSet (2) | infinite sets of tasks; x changes while tasks remain |

That they are false is a hand argument [ARG]; for "history only", "prophecy only" and similar it is also what the search of section 3 finds.

## 6. The library: improvements made and proposed

**Made and proved, in this directory**

1. **`AuxStutterSet` (new, 147 obligations): a stuttering variable whose value is a finite set.** A change of x hands out the set `S(x, x')`; each stuttering step removes one element; x changes again only when the set is empty. This is the right tool when one step is the linearization point of several operations. It is derived from AuxStutter and AuxHistory. Lamport and Merz get the same effect by a counter over an arbitrary well-founded order; the counter of the library ranges over Nat only.

       \AA x : Finite(x) => \EE q : Drop(x, q)

2. **`AuxStutterT`, `AuxStutterSetT`, `AuxPredictT` (generated by `gen_tuples2.py`)**: the theorems for tuples of 2 to 6 variables. The snapshot needs 6; the kernel library stopped at 5 and had no such version for stuttering and single predictions.
3. **Statements cut into named pieces** (`Counts0`, `CountsA`, `FinA`, `PossibleA`, `Start`...). PTL treats a formula as an atom, so a client must prove the pieces under the same names. Unnamed bodies force the client to copy them.
4. **Two idioms that need no library change.** (a) Instead of a tuple version, introduce a variable `z` equal to the tuple (5 lines, `DiskRefine`, step `<1>2`); this works for any size. (b) When some hidden variables keep their value, introduce a variable equal to each *new* component, then use EEIntro with variables only (`SnapStep2`, steps `<1>6` to `<1>8`).

**A rule of use that belongs in the header of AuxStutter.** The tuple given to a stuttering theorem must contain *all* the variables of the implementation, except those that never change alone (`m` in example 1). The theorem only says that the variables of the tuple are unchanged during an inserted step. A variable left out may change in that very step, and the specification then sees two steps at once. This is why the snapshot needs 6 variables. It is not a soundness matter: the refinement simply cannot be proved.

**Proposed, by decreasing benefit**
1. AAElim and EEIntro with state functions. All `T` modules disappear (five modules, 680 lines), as well as both idioms above. This confirms the recommendation of the kernel report.
2. EEIntro for `\EE x, y` with a variable for x and a state function for y, and equality of `\EE x, y : F` with `\EE x : \EE y : F`.
3. Put AuxStutterSet in the library, and the named pieces in the base modules.

## 7. Obstacles met, with the way around

| # | Obstacle | Way around |
|---|---|---|
| 1 | A lemma `ASSUME NEW VARIABLE ..., A PROVE B` where A or B has a prime could not be used by the first-order backends (cited in `BY` without PTL) | state it as `A => B` and cite it with PTL, or inline it |
| 2 | PTL uses such a lemma only for variables of the same names; SANY refuses a bound variable whose name is declared in scope | give closed formulas a name at module level (`LateSpec`, `HighSpec`) and use the names of the lemma |
| 3 | `WF` or `ENABLED` of an instance and the same formula written in the client are different atoms for PTL | define `Fair` and `CanWork` in the instantiated module (known, README of the examples) |
| 4 | `a # b` and `~(a = b)` are different atoms for PTL: a correct step failed silently | write one form everywhere |
| 5 | A fact given to EEElim must declare exactly the variables of one quantifier | the flat `SUFFICES` form of section 5 |
| 6 | `--parser sany`: `DEF One!Assump`, where Assump names an ASSUME of an instance, stops tlapm ("Invalid definition reference in BY proof"); the default parser accepts it | give the body of the assumption its own definition (`Params`) |
| 7 | The default parser accepts `[]A` where A is defined as `[B]_v`; SANY refuses it | write the brackets under `[]` |
| 8 | `IsFiniteSet` of an instantiated module is another operator than `IsFiniteSet` | one lemma, `BY DEF Q!IsFiniteSet, IsFiniteSet` |
| 9 | "Instancing produces parametric axioms" is printed for each parametrized INSTANCE of a module with an ASSUME | none needed. In a small test, an instantiated assumption that is false could not be used to prove FALSE (default parser) [RUN] |
| 10 | The library of `run-int` has FiniteSetTheorems but not Functions and Folds, which it extends | local copies |
| 11 | On a loaded machine (load above 10 on 4 cores) some obligations need more than their time limit | `R="first last" ./t.sh` for a range of lines; run again when quiet |

Causes were not investigated in the code of tlapm; 1 is the behavior observed on two lemmas (rows 1 to 8 [RUN]).

## 8. For whoever continues

- `./run_all.sh` and `./run_all.sh -s` rerun everything (about 10 minutes each on a busy machine).
- Natural next steps: fairness for `SnapStep2` (the scheme is in `DiskRefine`: `Progress` and one PTL step), and the full algorithm of Afek et al., whose reads end; a generic linearizability module as in the paper; the converse theorems of examples 1, 2a and 4.
