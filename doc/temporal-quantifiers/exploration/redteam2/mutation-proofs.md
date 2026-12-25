# Red team, round 2, lens 4: mutation testing of the complete proofs

Tree /home/user/wt/audit2 (7251840d), binary /home/user/ee-work/run-audit2/tlapm.
Scratch: /home/user/ee-work/redteam2/mutation-proofs/ (scripts, `res-*.jsonl`, `keep/`).

## Result

**No false theorem was proved.** Of 4006 mutants, 309 were rejected before proving (parse error, or a cited step out of scope), 3256 were killed and 441 survived.
I judged each of the 441 survivors valid. These verdicts are hand proof sketches, not machine-checked.
There is one finding, of severity DOC.

## Findings

### F1 (DOC): SANY accepts a repeated variable name within one ASSUME

`TLAPS.tla` says "SANY forbids the reuse of a name". That holds for a name already declared in an enclosing scope, but `ASSUME NEW VARIABLE d, NEW VARIABLE d PROVE ...` is accepted by `--parser sany`. A second declaration of another kind (VARIABLE then CONSTANT) is rejected.

I found no unsoundness. The second declaration hides the first, and obligations print them as `d` and `d_1`. False lemmas such as `ASSUME NEW VARIABLE d, [](d = 1), NEW VARIABLE d PROVE [](d = 1)` are not proved by PTL, SMT, Zenon or Isabelle, and EEElim, EEIntro and AAIntro refused the uses that would confuse the two variables (`keep/Dup.tla`, `keep/Dup3.tla`).

Command: `tlapm --cleanfp --toolbox 0 0 --parser sany Dup3.tla`. Suggested fix: reword the comment.

## Baseline: every module is completely proved

`--cleanfp --strict`, exit code 0, all obligations proved, with both parsers. No module of this list contains an OMITTED proof (the word occurs once, in a comment of HourEE).

| module | obligations | default parser (s) | SANY (s) |
|---|---|---|---|
| QueueLog | 98 | 1.2 | 2.2 |
| MinMaxProps | 102 | 1.9 | 3.3 |
| CounterMC | 172 | 1.6 | 2.7 |
| ProdConsMC | 66 | 0.9 | 2.1 |
| TwoCountersMC | 62 | 1.1 | 2.2 |
| FairMC | 161 | 1.6 | 3.6 |
| QueueProps | 83 | 6.1 | 7.7 |
| FairMC2 | 65 | 1.0 | 2.6 |
| FairSF2 | 82 | 1.7 | 3.8 |
| CounterFair | 54 | 1.2 | 3.3 |
| ProdConsFair | 107 | 2.4 | 4.6 |
| ToggleSF | 79 | 2.4 | 4.0 |
| CutPoint | 46 | 0.6 | 2.3 |
| NotMachineClosed | 202 | 3.1 | 4.5 |
| LossyBatch | 44 | 0.5 | 1.9 |
| SendIntP | 82 | 5.7 | 7.1 |
| MinMaxRefine | 287 | 17.7 | 19.1 |
| ClockCountdown | 87 | 1.7 | 2.6 |
| StutterPace | 71 | 1.7 | 3.2 |
| HourEE | 47 | 1.0 | 2.7 |
| RefineFIFO | 103 | 2.4 | 6.4 |
| TwoStageFIFO | 110 | 7.1 | 9.0 |
| Chain | 10 | 0.9 | 2.3 |
| SendSetUndoEE | 211 | 13.6 | 15.8 |
| AnyEnvironment | 48 | 0.4 | 1.7 |
| Visible | 81 | 2.6 | 4.4 |
| RingTwoStage | 194 | 10.1 | 9.9 |

## Method

- One textual mutation per run, on a copy of the whole directory. A mutated specification is run against every module that depends on it.
- **Survival** depends on the kind of mutant. Specification mutants: all dependent modules completely proved. Statement and collision mutants: the proof of that theorem completely proved. (k) and (k2): the rule step itself still accepted.
- **Partial survivors.** For specification mutants I also computed which theorems stay completely proved (with the lemmas they cite) although other theorems fail, and judged each of these pairs. None is false.
- Mutants of (a) to (e) and (g) come from regular expressions. Specification mutants were sampled (at most 3 per operator and module, 503 of 1621), and so were alpha-collisions (at most 14 per module). (f) and (h) are 223 hand-written mutants.
- Operator (i), the witness of an EEIntro step, has no row of its own: it is covered by the mutants of `[](x = t)` in (c), (d), (k2) and (corr).
- Three operators were added to the brief: (k2) mutates the statements of steps cited or proved by a rule; (2j) adds a name collision to an already killed statement mutant; (corr) applies a killed replacement to every occurrence in the theorem and its proof.
- Runs used `--stretch 0.25`, which can only turn a proof into a failure.

## Mutation table by operator

| operator | generated | rejected by the parser / scope | killed | surviving, valid | surviving, FALSE |
|---|---|---|---|---|---|
| (a) drop conjunct | 329 | 2 | 243 | 84 | 0 |
| (b) strengthen | 396 | 22 | 288 | 86 | 0 |
| (c) swap | 221 | 7 | 199 | 15 | 0 |
| (d) constants/arith. | 159 | 0 | 143 | 16 | 0 |
| (e) \EE/\AA | 86 | 0 | 86 | 0 | 0 |
| (f) history/prophecy/clock | 103 | 0 | 100 | 3 | 0 |
| (g) subscripts | 108 | 0 | 105 | 3 | 0 |
| (h) cut/closure | 120 | 0 | 103 | 17 | 0 |
| (j) alpha-collision | 310 | 50 | 186 | 74 | 0 |
| (k) facts of rule steps | 637 | 139 | 497 | 1 | 0 |
| (k2) statements around rule steps | 937 | 7 | 822 | 108 | 0 |
| (2j) killed mutant + collision | 300 | 76 | 217 | 7 | 0 |
| (corr) block-wide replacement | 300 | 6 | 267 | 27 | 0 |
| **total** | 4006 | 309 | 3256 | 441 | 0 |

"Rejected" for (k) means that the substituted step name is not visible at that point.

## Mutation table by module (killed/surviving)

| module | a | b | c | d | e | f | g | h | j | k | k2 | 2j | corr | total |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| MinMaxRefine | 10/7 | 17/7 | 27/3 | 11/8 | 8/0 | 7/0 | 7/0 |  | 9/5 | 30/0 | 27/4 | 34/1 | 21/3 | 208/38 |
| MinMaxProps | 6/5 | 13/1 | 10/1 | 3/0 | 2/0 |  | 4/0 |  | 12/2 | 11/0 | 13/2 | 17/0 | 5/5 | 96/16 |
| QueueLog | 6/0 | 10/2 | 11/0 | 3/0 | 4/0 | 6/0 | 3/0 |  | 11/3 | 20/0 | 27/4 | 15/0 | 10/0 | 126/9 |
| QueueProps | 2/2 | 8/2 | 5/0 | 2/0 | 2/0 |  |  |  | 6/2 | 3/0 | 4/0 | 3/3 | 5/2 | 40/11 |
| MinMax1 | 3/0 | 3/0 | 1/1 | 3/0 |  |  | 2/0 |  |  |  |  |  |  | 12/1 |
| MinMax2 | 3/0 | 3/0 | 2/0 | 3/0 |  |  | 2/0 |  |  |  |  |  |  | 13/0 |
| Log | 3/0 | 3/0 | 1/1 | 3/0 |  |  | 2/0 |  |  |  |  |  |  | 12/1 |
| Queue | 3/0 | 2/0 | 0/1 | 3/0 |  |  | 2/0 |  |  |  |  |  |  | 10/1 |
| CounterMC | 19/6 | 15/6 | 12/0 | 4/0 | 3/0 | 6/0 | 7/0 | 12/1 | 12/0 | 41/0 | 65/5 | 17/1 | 26/2 | 239/21 |
| ProdConsMC | 10/8 | 5/6 | 13/0 | 3/0 | 2/0 | 1/0 | 3/0 | 9/2 | 7/3 | 19/0 | 55/2 | 3/0 | 21/0 | 151/21 |
| TwoCountersMC | 8/5 | 5/3 | 9/0 | 3/0 | 2/0 | 2/0 | 3/0 | 9/2 | 10/1 | 17/0 | 54/2 | 4/0 | 17/0 | 143/13 |
| FairMC | 18/9 | 17/9 | 12/0 | 6/0 | 4/0 | 7/0 | 8/2 | 12/0 | 9/1 | 50/0 | 62/10 | 12/0 | 22/3 | 239/34 |
| FairMC2 | 9/3 | 9/3 | 4/0 | 3/0 | 3/0 | 2/0 | 5/0 | 10/2 | 5/0 | 18/0 | 26/1 | 1/0 | 10/0 | 105/9 |
| FairSF2 | 10/3 | 11/3 | 4/0 | 3/0 | 3/0 | 3/0 | 5/0 | 10/2 | 8/0 | 20/0 | 29/1 | 4/0 | 8/0 | 118/9 |
| CounterFair | 5/2 | 6/1 | 3/0 | 3/0 | 2/0 |  | 3/0 | 11/2 | 5/1 | 12/0 | 44/4 | 1/0 | 8/1 | 103/11 |
| ProdConsFair | 17/7 | 22/3 | 16/1 | 3/0 | 4/0 | 3/0 | 3/0 | 9/2 | 6/7 | 35/0 | 81/7 | 20/0 | 17/6 | 236/33 |
| ToggleSF | 11/5 | 17/4 | 10/0 | 3/0 | 2/0 | 1/0 | 3/0 | 9/2 | 7/6 | 15/0 | 65/3 | 8/0 | 14/0 | 165/20 |
| CutPoint | 12/4 | 9/2 | 3/0 | 3/0 | 3/0 |  | 2/1 | 7/0 | 8/2 | 13/0 | 17/1 | 9/0 | 7/0 | 93/10 |
| NotMachineClosed | 24/0 | 21/11 | 2/0 | 14/1 | 3/0 |  | 3/0 | 5/2 | 10/1 | 70/0 | 66/6 | 18/0 | 15/4 | 251/25 |
| ProdCons | 3/0 | 2/0 | 2/0 | 3/0 |  |  | 2/0 |  |  |  |  |  |  | 12/0 |
| SendIntP | 5/0 | 10/1 | 3/0 | 1/0 | 5/0 | 11/0 | 3/0 |  | 4/5 | 18/0 | 20/3 | 4/0 | 2/0 | 86/9 |
| LossyBatch | 2/1 | 6/0 | 1/0 | 2/1 | 3/0 | 9/1 | 3/0 |  | 7/2 | 7/0 | 15/4 | 2/0 | 3/0 | 60/9 |
| SendSetUndoEE | 7/2 | 9/0 | 7/0 | 7/0 | 10/0 | 8/1 |  |  | 9/5 | 23/0 | 40/14 | 16/0 | 16/0 | 152/22 |
| ClockCountdown | 1/2 | 3/1 | 3/0 | 4/0 | 2/0 | 5/0 | 3/0 |  | 2/1 | 16/0 | 16/7 | 0/0 | 4/0 | 59/11 |
| StutterPace | 3/0 | 4/0 | 5/0 | 6/0 | 4/0 | 9/0 | 3/0 |  | 8/3 | 7/0 | 30/11 | 3/0 | 6/0 | 88/14 |
| HourEE | 7/1 | 7/2 | 1/0 | 4/0 | 3/0 | 2/0 | 5/0 |  | 10/3 | 9/0 | 7/5 | 8/0 | 4/0 | 67/11 |
| SendInt1 | 3/0 | 3/0 | 0/2 |  |  |  | 1/0 |  |  |  |  |  |  | 7/2 |
| SendInt2 | 3/0 | 3/0 | 2/1 |  |  | 3/1 | 2/0 |  |  |  |  |  |  | 13/2 |
| SendSet | 3/0 | 1/1 | 3/0 | 2/0 |  | 2/0 | 1/0 |  |  |  |  |  |  | 12/1 |
| SendSetUndo | 3/0 | 2/0 | 2/0 | 1/0 |  | 1/0 | 1/0 |  |  |  |  |  |  | 10/0 |
| HourMin | 2/1 |  | 0/0 | 3/0 |  | 2/0 | 2/0 |  |  |  |  |  |  | 9/1 |
| RefineFIFO | 1/0 | 5/2 |  | 3/0 | 1/0 | 3/0 |  |  |  | 3/0 | 2/0 |  | 1/0 | 19/2 |
| TwoStageFIFO | 2/0 | 5/2 | 5/0 | 2/0 |  | 2/0 |  |  | 10/4 | 4/0 | 12/2 | 6/1 | 8/0 | 56/9 |
| RingTwoStage | 3/5 | 7/3 | 12/4 | 10/4 |  |  |  |  | 8/6 | 4/0 | 14/2 | 10/1 | 13/0 | 81/25 |
| Chain |  | 2/0 | 1/0 |  |  |  |  |  |  |  | 1/1 |  | 0/1 | 4/2 |
| Visible | 0/2 | 12/9 |  | 4/0 | 5/0 |  |  |  | 2/3 | 20/1 | 24/5 | 1/0 | 3/0 | 71/20 |
| AnyEnvironment | 5/3 | 5/2 | 2/0 | 1/2 | 3/0 | 2/0 | 3/0 |  | 1/8 | 12/0 | 6/2 | 1/0 | 1/0 | 42/17 |
| Channel | 2/1 |  |  | 1/0 |  |  |  |  |  |  |  |  |  | 3/1 |
| HiddenSpecs |  |  | 3/0 | 1/0 | 3/0 | 3/0 |  |  |  |  |  |  |  | 10/0 |
| InnerFIFO | 3/0 | 2/0 |  | 3/0 |  |  | 3/0 |  |  |  |  |  |  | 11/0 |
| InnerRing | 3/0 | 2/0 | 2/0 | 3/0 |  |  | 3/0 |  |  |  |  |  |  | 13/0 |
| InnerTwoStage | 3/0 | 2/0 |  | 3/0 |  |  | 3/0 |  |  |  |  |  |  | 11/0 |

## Cross-checks

- **SANY.** All 441 survivors and 229 killed mutants were re-run with `--parser sany` (670 runs). The verdicts agree everywhere, except that SANY rejects 28 collision mutants (21 survivors, 7 killed) that redeclare a name in scope.
- **Stored results.** 410 killed mutants were re-run without `--cleanfp` on top of the fingerprints of the unmutated proof (6696 stored results reused). No false mutant passed on a stale result. Two mutants (h169, m737) passed there and had failed in the clean run; the harness error below explains both, and both are valid.
- **Controls.** The 164 unmutated rule steps are accepted, and the 27 unmutated modules pass in the final harness.

## A harness error, found and corrected

From the statement campaign on, my runner set `ulimit -v 6000000`, to contain runaway z3 processes. This also stopped Isabelle from working, so 8 obligations in 6 modules (MinMaxRefine, QueueProps, SendIntP, SendSetUndoEE, ClockCountdown, StutterPace) failed whatever the mutation, which hid possible survivors.

I repeated without the limit the 294 runs that had failed on one of these lines (271 mutants and 23 SANY runs). 18 mutants changed from killed to surviving, all valid, and the tables show the corrected results. The original results are in `capped/`.

A few kills may still be solver timeouts under load. That costs coverage; it does not affect the verdicts on the survivors.

## What held

- **EEHistory** refused h' in the update, an extra guard, a missing conjunct and every changed subscript.
- **EEClock** refused every change of the initial value, the step, the subscript or the fairness; **EEPace** every change of the step, the subscript or the fairness.
- **EEProphecy** refused a state-dependent set and p' in place of p. With an empty set its premise `Pi # {}` is not provable.
- **EEIntro, EEElim, AAIntro, AAElim**: no rule step was accepted after deletion of one of its cited facts. One replacement was accepted, by an equivalent fact.
- \EE and \AA exchanged in a statement or a definition: all 86 mutants killed.
- The five most instructive failed attacks are in `keep/`: `hist-hprime`, `proph-state-dependent`, `cut-can-rise`, `cut-no-fall`, `pace-flipped`.

## Run times

About 80 minutes of wall time for the campaigns, on a machine shared with other jobs (load 15 to 35), plus about 34 minutes for the corrective re-runs. This exceeds the 90 minutes of the brief. Mean time per mutant, summed over the modules run: 0.2 s (k), 0.3 s (k2), 1.9 s (statements), 9 s (hand-written), 17.5 s (specifications).

## Not covered

- 1118 generated specification mutants, 475 alpha-collisions and 305 mutants of proof steps were not run (sampling).
- Only one mutation at a time, except for (2j) and (corr).
- Definitions used only as proof invariants (Inv, TypeOK, NextAll, ...) were not mutated: a mutation there cannot falsify a theorem.
- The negative modules of the experiments (Neg*.tla) and SendSetUndoGeneral (which has OMITTED steps) were not used.
- Survivors were not run with the unmodified upstream binary, since none is false.
- I read the code of e_tquant.ml only for EEIntro, EEElim, AAIntro and AAElim.

## All surviving mutants, with verdicts

"Conclusion weakened": a conjunct of the conclusion replaced by TRUE, [] replaced by <> or removed, <=> replaced by =>. The original theorem implies the mutant.

For (k2) the question is whether the inference is still valid, not whether the mutated step is true. Every survivor is one of: a cited fact with one hypothesis less, hence stronger; another state function as witness in `[](x = t)`; an instance of EEHistory with exchanged parameters; another variable witness; a step whose changed part the rule step does not use.

For (j) every survivor is the original valid lemma with one variable renamed, or its instance where two variables coincide.

For (2j) the collision undoes the exchange of arguments: each is an instance of the original lemma.

For (corr):

- conclusion weakened: ProdConsFair.Both, HighProps, Typing, subscripts of Aux;
- consistent exchange of mi and ma, or of declared variables;
- S(x) and S5(x) are redundant in NotMC2, NotMC3 and NotMC5, because the cut taken at the bad state already refutes CL;
- `~b => c` is also an invariant in FairMC.Aux;
- h is redundant in the subscripts of FairnessH, and Sub is trivial.

### (k) facts of rule steps: 1

- m4814 (k) Visible:63 `<2>2` -> `<2>1`: ~High(r) and High(r) => FALSE are the same fact for EEElim

### (k2) statements around rule steps (the rule step still accepts): 108

- m4912 AnyEnvironment:32 `Polite(d)` -> `TRUE`
- m4911 AnyEnvironment:32 `Arbiter(d)` -> `TRUE`
- m4198 ClockCountdown:26 `Halt` -> `TRUE`
- m4237 ClockCountdown:74 `Clock(t)` -> `TRUE`
- m4236 ClockCountdown:74 `Hist(t, h)` -> `TRUE`
- m4197 ClockCountdown:26 `Clock(t)` -> `TRUE`
- m4205 ClockCountdown:29 `Ticks(t, h)` -> `TRUE`
- m4206 ClockCountdown:29 `Halt` -> `TRUE`
- m4204 ClockCountdown:29 `Clock(t)` -> `TRUE`
- m2403 CounterFair:59 `G!LS(g)` -> `TRUE`
- m2402 CounterFair:59 `G!LW(g)` -> `TRUE`
- m2404 CounterFair:59 `[](b => g = x)` -> `TRUE`
- m1109 CounterMC:201 `[](b => g = x)` -> `TRUE`
- m1054 CounterMC:165 `L(y)` -> `TRUE`
- m1108 CounterMC:201 `L(g)` -> `TRUE`
- m1967 FairMC:222 `LS(g)` -> `TRUE`
- m1945 FairMC:218 `[](b => y = x)` -> `TRUE`
- m1969 FairMC:223 `[](b => y = x)` -> `TRUE`
- m1966 FairMC:222 `LW(g)` -> `TRUE`
- m4435 HourEE:58 `Stut(s)` -> `TRUE`
- m4429 HourEE:56 `Stut(s)` -> `TRUE`
- m4430 HourEE:56 `FairSpec` -> `TRUE`
- m4437 HourEE:58 `FairSpec` -> `TRUE`
- m3891 LossyBatch:55 `Pred(q)` -> `TRUE`
- m3886 LossyBatch:53 `Pred(q)` -> `TRUE`
- m3887 LossyBatch:53 `Spec` -> `TRUE`
- m3893 LossyBatch:55 `Spec` -> `TRUE`
- m223 MinMaxRefine:135 `Rec(mi,ma,h)` -> `TRUE`
- m224 MinMaxRefine:135 `Spec2(mi,ma)` -> `TRUE`
- m316 MinMaxRefine:261 `Spec1(y)` -> `TRUE`
- m3406 NotMachineClosed:51 `L1(y)` -> `TRUE`
- m3476 NotMachineClosed:86 `L2(y)` -> `TRUE`
- m3390 NotMachineClosed:46 `D1(x)` -> `TRUE`
- m3385 NotMachineClosed:44 `D1(x)` -> `TRUE`
- m2657 ProdConsFair:117 `[](b => g = x)` -> `TRUE`
- m2837 ProdConsFair:163 `LS(y1,y2)` -> `TRUE`
- m2838 ProdConsFair:163 `[](b => y1 = p /\ y2 = q)` -> `TRUE`
- m2656 ProdConsFair:117 `G!LS(g)` -> `TRUE`
- m2771 ProdConsFair:145 `LW(y1,y2)` -> `TRUE`
- m574 QueueLog:102 `SpecH(q,h)` -> `TRUE`
- m4707 RingTwoStage:184 `Low(reg, arr, hd, cnt)!Spec` -> `TRUE`
- m3777 SendIntP:38 `Spec` -> `TRUE`
- m3801 SendIntP:77 `SpecP(q)` -> `TRUE`
- m3776 SendIntP:38 `Pred(q)` -> `TRUE`
- m4013 SendSetUndoEE:58 `Arr(u, S, a)` -> `TRUE`
- m4012 SendSetUndoEE:58 `One(u, e, b)` -> `TRUE`
- m4068 SendSetUndoEE:180 `Arr(u, Data, p)` -> `TRUE`
- m4066 SendSetUndoEE:180 `SU(u)!SpecU` -> `TRUE`
- m4023 SendSetUndoEE:60 `Arr(u, S, a)` -> `TRUE`
- m4060 SendSetUndoEE:178 `Arr(u, Data, p)` -> `TRUE`
- m4059 SendSetUndoEE:178 `SU(u)!SpecU` -> `TRUE`
- m4021 SendSetUndoEE:60 `One(u, e, b)` -> `TRUE`
- m4352 StutterPace:52 `Pace(a, t)` -> `TRUE`
- m4354 StutterPace:52 `Stut(n, a)` -> `TRUE`
- m4366 StutterPace:55 `Stut(n, a)` -> `TRUE`
- m4353 StutterPace:52 `Pending(a, t, b)` -> `TRUE`
- m4364 StutterPace:55 `Pending(a, t, b)` -> `TRUE`
- m4343 StutterPace:49 `Stut(n, a)` -> `TRUE`
- m4342 StutterPace:49 `Pace(a, t)` -> `TRUE`
- m4363 StutterPace:55 `Pace(a, t)` -> `TRUE`
- m3039 ToggleSF:112 `[](b => g = x)` -> `TRUE`
- m3038 ToggleSF:112 `G!LS(g)` -> `TRUE`
- m3037 ToggleSF:112 `G!LW(g)` -> `TRUE`
- m4589 TwoStageFIFO:109 `Mid(reg, buf)!Spec` -> `TRUE`
- m2380 CounterFair:52 `<=>` -> `=>`
- m1941 FairMC:218 `[]` -> `<>`
- m3510 NotMachineClosed:115 `<>` -> `[]`
- m519 QueueLog:77 `\in` -> `=`
- m520 QueueLog:77 `=>` -> `<=>`
- m3994 SendSetUndoEE:45 `=>` -> `<=>`
- m3993 SendSetUndoEE:45 `\in` -> `=`
- m4793 Visible:46 `[]` -> `<>`
- m4794 Visible:46 `[]` -> ``
- m4735 Chain:12 `Low(reg0, arr0, hd0, cnt0)` -> `Low(arr0,reg0, hd0, cnt0)`
- m1042 CounterMC:158 `Fall(t,c,b)` -> `Fall(c,t,b)`
- m961 CounterMC:74 `Rec(b,t,h)` -> `Rec(t,b,h)`
- m3189 CutPoint:54 `Fall(x,t,c)` -> `Fall(t,x,c)`
- m1891 FairMC:194 `Bad(x,t,c)` -> `Bad(t,x,c)`
- m1894 FairMC:197 `Fall(x,t,c,b)` -> `Fall(t,x,c,b)`
- m1799 FairMC:111 `Rec(x,b,t,h)` -> `Rec(b,x,t,h)`
- m2126 FairMC2:101 `Rec(x,b,t,h)` -> `Rec(b,x,t,h)`
- m2290 FairSF2:143 `Rec(x,b,t,hr)` -> `Rec(b,x,t,hr)`
- m396 MinMaxProps:82 `Spec2(mi,ma)` -> `Spec2(ma,mi)`
- m397 MinMaxProps:82 `Spec2(m1,m2)` -> `Spec2(m2,m1)`
- m217 MinMaxRefine:134 `Rec(mi,ma,h)` -> `Rec(ma,mi,h)`
- m2763 ProdConsFair:143 `LS(g1,g2)` -> `LS(g2,g1)`
- m2828 ProdConsFair:161 `LW(g1,g2)` -> `LW(g2,g1)`
- m1318 ProdConsMC:113 `Rec1(b,t,h1)` -> `Rec1(t,b,h1)`
- m1331 ProdConsMC:117 `Rec2(b,t,h1,h2)` -> `Rec2(t,b,h1,h2)`
- m570 QueueLog:102 `posbar(q,h)` -> `posbar(h,q)`
- m4705 RingTwoStage:185 `bufbar(arr, hd, cnt)` -> `bufbar(hd,arr, cnt)`
- m4020 SendSetUndoEE:60 `Merge(S, e, a, b)` -> `Merge(e,S, a, b)`
- m4065 SendSetUndoEE:180 `ybar(u, p)` -> `ybar(p,u)`
- m4362 StutterPace:56 `More(a, b)` -> `More(b,a)`
- m4345 StutterPace:50 `Pending(a, t, b)` -> `Pending(t,a, b)`
- m1550 TwoCountersMC:112 `Rec2(b,t,h2)` -> `Rec2(t,b,h2)`
- m1537 TwoCountersMC:108 `Rec1(b,t,h1)` -> `Rec1(t,b,h1)`
- m4587 TwoStageFIFO:109 `qbar(reg, buf)` -> `qbar(buf,reg)`
- m4431 HourEE:58 `59` -> `58`
- m3440 NotMachineClosed:76 `#` -> `=`
- m3986 SendSetUndoEE:43 `{}` -> `{0}`
- m3992 SendSetUndoEE:45 `{}` -> `{0}`
- m4306 StutterPace:29 `= 0` -> `= 1`
- m4821 Visible:61 `~` -> ``
- m1944 FairMC:218 `\AA` -> `\EE`
- m1943 FairMC:218 `\EE` -> `\AA`
- m4819 Visible:60 `\EE` -> `\AA`
- m4795 Visible:45 `\EE` -> `\AA`

### Theorem statements: 174

- m4838 (a) AnyEnvironment:55 `Safe` -> `TRUE`: conclusion weakened
- m4836 (a) AnyEnvironment:55 `Responds(btn)` -> `TRUE`: conclusion weakened
- m2332 (a) CounterFair:38 `S(g)` -> `TRUE`: conclusion weakened
- m2330 (a) CounterFair:38 `L(g)` -> `TRUE`: conclusion weakened
- m785 (a) CounterMC:108 `(c = (x # 0))` -> `TRUE`: conclusion weakened
- m783 (a) CounterMC:106 `[]Inw(t,c,b)` -> `TRUE`: conclusion weakened
- m765 (a) CounterMC:44 `[](b => h = x)` -> `TRUE`: conclusion weakened
- m764 (a) CounterMC:44 `L(h)` -> `TRUE`: conclusion weakened
- m784 (a) CounterMC:107 `[][Step(t,c,b)]_<<x, t, c, b>>` -> `TRUE`: conclusion weakened
- m767 (a) CounterMC:44 `S(h)` -> `TRUE`: conclusion weakened
- m3100 (a) CutPoint:28 `<>(b /\ D(x))` -> `TRUE`: conclusion weakened
- m3103 (a) CutPoint:28 `Cut(b)` -> `TRUE`: conclusion weakened
- m3101 (a) CutPoint:28 `D(x)` -> `TRUE`: conclusion weakened
- m3104 (a) CutPoint:28 `b` -> `TRUE`: conclusion weakened
- m1622 (a) FairMC:147 `[]Inw(c,b)` -> `TRUE`: conclusion weakened
- m1595 (a) FairMC:61 `S(h)` -> `TRUE`: conclusion weakened
- m1625 (a) FairMC:149 `(b = TRUE)` -> `TRUE`: conclusion weakened
- m1623 (a) FairMC:148 `[][Step(x,t,c,b)]_<<x, t, c, b>>` -> `TRUE`: conclusion weakened
- m1593 (a) FairMC:61 `[](b => h = x)` -> `TRUE`: conclusion weakened
- m1624 (a) FairMC:149 `(c = ~Init(x)) /\ (b = TRUE)` -> `TRUE`: conclusion weakened
- m1604 (a) FairMC:94 `(LS(z) <=> SF_z(Act(z)))` -> `TRUE`: conclusion weakened
- m1592 (a) FairMC:61 `LS(h)` -> `TRUE`: conclusion weakened
- m1591 (a) FairMC:61 `LW(h)` -> `TRUE`: conclusion weakened
- m2003 (a) FairMC2:51 `LW(h)` -> `TRUE`: conclusion weakened
- m2004 (a) FairMC2:51 `[](b => h = x)` -> `TRUE`: conclusion weakened
- m2006 (a) FairMC2:51 `S(h)` -> `TRUE`: conclusion weakened
- m2166 (a) FairSF2:64 `[](b => y = x)` -> `TRUE`: conclusion weakened
- m2165 (a) FairSF2:64 `LS(y)` -> `TRUE`: conclusion weakened
- m2168 (a) FairSF2:64 `S(y)` -> `TRUE`: conclusion weakened
- m337 (a) MinMaxProps:80 `SafeProp` -> `TRUE`: conclusion weakened
- m332 (a) MinMaxProps:75 `LiveProp` -> `TRUE`: conclusion weakened
- m333 (a) MinMaxProps:75 `SafeProp` -> `TRUE`: conclusion weakened
- m357 (a) MinMaxProps:101 `InitH(mi,ma,h)` -> `TRUE`: InitH is redundant: a Respond step makes turn "input", an InputNum step "output"
- m336 (a) MinMaxProps:80 `LiveProp` -> `TRUE`: conclusion weakened
- m5 (a) MinMaxRefine:57 `I2(mi,ma)!MinusInfinity = MinusInfinity` -> `TRUE`: conclusion weakened
- m2 (a) MinMaxRefine:44 `Infinity # MinusInfinity` -> `TRUE`: conclusion weakened
- m74 (a) MinMaxRefine:196 `I1(y)!setMin(T) = lo` -> `TRUE`: conclusion weakened
- m73 (a) MinMaxRefine:196 `I1(y)!setMax(T) = hi` -> `TRUE`: conclusion weakened
- m65 (a) MinMaxRefine:168 `s =< hi` -> `TRUE`: conclusion weakened
- m1 (a) MinMaxRefine:44 `MinusInfinity \notin Int` -> `TRUE`: conclusion weakened
- m6 (a) MinMaxRefine:57 `I2(mi,ma)!Infinity = Infinity` -> `TRUE`: conclusion weakened
- m2465 (a) ProdConsFair:63 `LW(y1,y2)` -> `TRUE`: conclusion weakened
- m2469 (a) ProdConsFair:64 `y1 = p` -> `TRUE`: conclusion weakened
- m2459 (a) ProdConsFair:61 `G!LW(g)` -> `TRUE`: LW is redundant: SF implies WF
- m2466 (a) ProdConsFair:63 `LS(y1,y2)` -> `TRUE`: conclusion weakened
- m2467 (a) ProdConsFair:64 `[](b => y1 = p /\ y2 = q)` -> `TRUE`: conclusion weakened
- m2464 (a) ProdConsFair:63 `S(y1,y2)` -> `TRUE`: conclusion weakened
- m1144 (a) ProdConsMC:27 `Fair <=> L(p,q)` -> `TRUE`: conclusion weakened
- m1145 (a) ProdConsMC:28 `Spec <=> S(p,q) /\ L(p,q)` -> `TRUE`: conclusion weakened
- m2468 (a) ProdConsFair:64 `y2 = q` -> `TRUE`: conclusion weakened
- m1163 (a) ProdConsMC:67 `h2 = q` -> `TRUE`: conclusion weakened
- m1143 (a) ProdConsMC:26 `Safe <=> S(p,q)` -> `TRUE`: conclusion weakened
- m1166 (a) ProdConsMC:67 `h1 = p` -> `TRUE`: conclusion weakened
- m1161 (a) ProdConsMC:67 `L(h1,h2)` -> `TRUE`: conclusion weakened
- m1165 (a) ProdConsMC:67 `S(h1,h2)` -> `TRUE`: conclusion weakened
- m1162 (a) ProdConsMC:67 `[](b => h1 = p /\ h2 = q)` -> `TRUE`: conclusion weakened
- m606 (a) QueueProps:88 `Delivery` -> `TRUE`: conclusion weakened
- m607 (a) QueueProps:88 `NoInvention` -> `TRUE`: conclusion weakened
- m4638 (a) RingTwoStage:81 `Len(bufbar(arr, hd, cnt)) = cnt` -> `TRUE`: conclusion weakened
- m4627 (a) RingTwoStage:51 `Head(bufbar(arr, hd, cnt)) = arr[hd]` -> `TRUE`: conclusion weakened
- m4626 (a) RingTwoStage:50 `bufbar(arr, hd, cnt) # << >>` -> `TRUE`: conclusion weakened
- m4639 (a) RingTwoStage:82 `bufbar(arr, hd, cnt) = << >> <=> cnt = 0` -> `TRUE`: conclusion weakened
- m4628 (a) RingTwoStage:52 `Tail(bufbar(arr, hd, cnt)) = bufbar(arr, Slot(hd, 1), cnt - 1)` -> `TRUE`: conclusion weakened
- m3914 (a) SendSetUndoEE:38 `\EE p : Arr(u, {}, p)` -> `TRUE`: conclusion weakened
- m3915 (a) SendSetUndoEE:39 `\A S, e : (\EE p : Arr(u, S, p)) => \EE p : Arr(u, S \cup {e}, p)` -> `TRUE`: conclusion weakened
- m2885 (a) ToggleSF:57 `y1 = s` -> `TRUE`: conclusion weakened
- m2881 (a) ToggleSF:57 `L(y1,y2)` -> `TRUE`: conclusion weakened
- m2884 (a) ToggleSF:57 `S(y1,y2)` -> `TRUE`: conclusion weakened
- m2882 (a) ToggleSF:57 `[](b => y1 = s /\ y2 = c)` -> `TRUE`: conclusion weakened
- m2883 (a) ToggleSF:57 `y2 = c` -> `TRUE`: conclusion weakened
- m1382 (a) TwoCountersMC:57 `h1 = p` -> `TRUE`: conclusion weakened
- m1381 (a) TwoCountersMC:57 `S(h1,h2)` -> `TRUE`: conclusion weakened
- m1377 (a) TwoCountersMC:57 `L(h1,h2)` -> `TRUE`: conclusion weakened
- m1379 (a) TwoCountersMC:57 `h2 = q` -> `TRUE`: conclusion weakened
- m1378 (a) TwoCountersMC:57 `[](b => h1 = p /\ h2 = q)` -> `TRUE`: conclusion weakened
- m4740 (a) Visible:15 `q \in Seq(Message)` -> `TRUE`: conclusion weakened
- m2324 (b) CounterFair:28 `=>` -> `<=>`: both sides are the same formula
- m772 (b) CounterMC:106 `[]` -> `(deleted)`: conclusion weakened
- m759 (b) CounterMC:44 `[]` -> `(deleted)`: conclusion weakened
- m771 (b) CounterMC:106 `[]` -> `<>`: conclusion weakened
- m806 (b) CounterMC:175 `<=>` -> `=>`: conclusion weakened
- m794 (b) CounterMC:140 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m758 (b) CounterMC:44 `[]` -> `<>`: conclusion weakened
- m3105 (b) CutPoint:49 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m3094 (b) CutPoint:28 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m1634 (b) FairMC:179 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m1585 (b) FairMC:61 `[]` -> `<>`: conclusion weakened
- m1611 (b) FairMC:147 `[]` -> `(deleted)`: conclusion weakened
- m1610 (b) FairMC:147 `[]` -> `<>`: conclusion weakened
- m1601 (b) FairMC:94 `<=>` -> `=>`: conclusion weakened
- m1596 (b) FairMC:89 `<=>` -> `=>`: conclusion weakened
- m1586 (b) FairMC:61 `[]` -> `(deleted)`: conclusion weakened
- m1647 (b) FairMC:235 `<=>` -> `=>`: conclusion weakened
- m1600 (b) FairMC:94 `<=>` -> `=>`: conclusion weakened
- m2009 (b) FairMC2:85 `<=>` -> `=>`: conclusion weakened
- m1998 (b) FairMC2:51 `[]` -> `(deleted)`: conclusion weakened
- m1997 (b) FairMC2:51 `[]` -> `<>`: conclusion weakened
- m2159 (b) FairSF2:64 `[]` -> `(deleted)`: conclusion weakened
- m2171 (b) FairSF2:127 `<=>` -> `=>`: conclusion weakened
- m4387 (b) HourEE:45 `WF_` -> `SF_`: Next is always enabled: WF and SF coincide
- m2158 (b) FairSF2:64 `[]` -> `<>`: conclusion weakened
- m345 (b) MinMaxProps:102 `<=>` -> `=>`: conclusion weakened
- m67 (b) MinMaxRefine:180 `[]` -> `<>`: conclusion weakened
- m89 (b) MinMaxRefine:266 `<=>` -> `=>`: conclusion weakened
- m25 (b) MinMaxRefine:94 `[]` -> `(deleted)`: conclusion weakened
- m61 (b) MinMaxRefine:167 `=>` -> `<=>`: BoundsAdd: the right-hand side of the hypothesis implies S # {}: equivalent
- m62 (b) MinMaxRefine:167 `\E` -> `\A`: hypothesis strengthened: S empty or a singleton
- m68 (b) MinMaxRefine:180 `[]` -> `(deleted)`: conclusion weakened
- m24 (b) MinMaxRefine:94 `[]` -> `<>`: conclusion weakened
- m3258 (b) NotMachineClosed:182 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m3269 (b) NotMachineClosed:188 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m3215 (b) NotMachineClosed:23 `[]` -> `(deleted)`: conclusion weakened
- m3222 (b) NotMachineClosed:69 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m3238 (b) NotMachineClosed:106 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m3239 (b) NotMachineClosed:106 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m3221 (b) NotMachineClosed:69 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m3259 (b) NotMachineClosed:182 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m3249 (b) NotMachineClosed:114 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m3214 (b) NotMachineClosed:23 `[]` -> `<>`: conclusion weakened
- m3233 (b) NotMachineClosed:75 `<>` -> `[]`: `<>P` replaced by `[]P` on the left of `=>`: hypothesis strengthened
- m2441 (b) ProdConsFair:61 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m2453 (b) ProdConsFair:64 `[]` -> `(deleted)`: conclusion weakened
- m2452 (b) ProdConsFair:64 `[]` -> `<>`: conclusion weakened
- m1137 (b) ProdConsMC:27 `<=>` -> `=>`: conclusion weakened
- m1151 (b) ProdConsMC:67 `[]` -> `(deleted)`: conclusion weakened
- m1136 (b) ProdConsMC:26 `<=>` -> `=>`: conclusion weakened
- m1138 (b) ProdConsMC:28 `<=>` -> `=>`: conclusion weakened
- m1150 (b) ProdConsMC:67 `[]` -> `<>`: conclusion weakened
- m436 (b) QueueLog:31 `[]` -> `(deleted)`: conclusion weakened
- m435 (b) QueueLog:31 `[]` -> `<>`: conclusion weakened
- m592 (b) QueueProps:18 `[]` -> `(deleted)`: conclusion weakened
- m591 (b) QueueProps:18 `[]` -> `<>`: conclusion weakened
- m4534 (b) RefineFIFO:25 `[]` -> `(deleted)`: conclusion weakened
- m4533 (b) RefineFIFO:25 `[]` -> `<>`: conclusion weakened
- m4641 (b) RingTwoStage:87 `[]` -> `<>`: conclusion weakened
- m4635 (b) RingTwoStage:82 `<=>` -> `=>`: conclusion weakened
- m4642 (b) RingTwoStage:87 `[]` -> `(deleted)`: conclusion weakened
- m3730 (b) SendIntP:93 `<=>` -> `=>`: conclusion weakened
- m2860 (b) ToggleSF:55 `=>` -> `<=>`: the changed `=>` is inside the hypothesis `[](b => ...)`: hypothesis strengthened
- m2872 (b) ToggleSF:57 `[]` -> `(deleted)`: conclusion weakened
- m2871 (b) ToggleSF:57 `[]` -> `<>`: conclusion weakened
- m1366 (b) TwoCountersMC:57 `[]` -> `<>`: conclusion weakened
- m1367 (b) TwoCountersMC:57 `[]` -> `(deleted)`: conclusion weakened
- m4552 (b) TwoStageFIFO:20 `[]` -> `(deleted)`: conclusion weakened
- m4551 (b) TwoStageFIFO:20 `[]` -> `<>`: conclusion weakened
- m4749 (b) Visible:44 `<=>` -> `=>`: conclusion weakened
- m4742 (b) Visible:32 `[]` -> `<>`: conclusion weakened
- m4746 (b) Visible:39 `[]` -> `(deleted)`: conclusion weakened
- m4743 (b) Visible:32 `[]` -> `(deleted)`: conclusion weakened
- m4739 (b) Visible:15 `[]` -> `(deleted)`: conclusion weakened
- m4738 (b) Visible:15 `[]` -> `<>`: conclusion weakened
- m4762 (b) Visible:72 `<=>` -> `=>`: conclusion weakened
- m4745 (b) Visible:39 `[]` -> `<>`: conclusion weakened
- m4757 (b) Visible:59 `<=>` -> `=>`: conclusion weakened
- m346 (c) MinMaxProps:101 `InitH(mi,ma,h)` -> `InitH(ma,mi,h)`: defined formula does not depend on the order of mi, ma, or InitH is not needed
- m3 (c) MinMaxRefine:57 `I2(mi,ma)` -> `I2(ma,mi)`: defined formula does not depend on the order of mi, ma, or InitH is not needed
- m4 (c) MinMaxRefine:57 `I2(mi,ma)` -> `I2(ma,mi)`: defined formula does not depend on the order of mi, ma, or InitH is not needed
- m17 (c) MinMaxRefine:77 `Inv(mi,ma,h)` -> `Inv(ma,mi,h)`: the proof needs only x \in Int, h \subseteq Int and Inv(mi,ma,h)'
- m4604 (c) RingTwoStage:25 `Slot(hd, i)` -> `Slot(i,hd)`: (hd+i)%N is symmetric
- m4637 (c) RingTwoStage:82 `bufbar(arr, hd, cnt)` -> `bufbar(hd,arr, cnt)`: Len([i \in 1..cnt |-> ...]) = cnt whatever the array
- m4636 (c) RingTwoStage:81 `bufbar(arr, hd, cnt)` -> `bufbar(hd,arr, cnt)`: Len([i \in 1..cnt |-> ...]) = cnt whatever the array
- m59 (d) MinMaxRefine:168 `\cup` -> `\cap`: conclusion weakened
- m7 (d) MinMaxRefine:59 `=<` -> `<`: the hypothesis `\A s \in T : m < s` with m \in T is contradictory: vacuous
- m54 (d) MinMaxRefine:167 `=<` -> `<`: the hypothesis forces S = {} (lo < lo is false)
- m9 (d) MinMaxRefine:62 `>=` -> `>`: the hypothesis `\A s \in T : m < s` with m \in T is contradictory: vacuous
- m53 (d) MinMaxRefine:167 `=<` -> `<`: the hypothesis forces S = {} (lo < lo is false)
- m70 (d) MinMaxRefine:195 `=<` -> `<`: the hypothesis `\A s \in T : m < s` with m \in T is contradictory: vacuous
- m69 (d) MinMaxRefine:195 `=<` -> `<`: the hypothesis `\A s \in T : m < s` with m \in T is contradictory: vacuous
- m60 (d) MinMaxRefine:167 `{}` -> `{0}`: S = {0}: the bounds exist for {0,i}; S = {}: the hypothesis is contradictory; otherwise unchanged
- m4600 (d) RingTwoStage:24 `-1` -> `- 2`: the range of a parameter of the lemma shrinks (or is irrelevant): hypothesis strengthened
- m4629 (d) RingTwoStage:80 `-1` -> `- 2`: the range of a parameter of the lemma shrinks (or is irrelevant): hypothesis strengthened
- m4608 (d) RingTwoStage:31 `-1` -> `- 2`: the range of a parameter of the lemma shrinks (or is irrelevant): hypothesis strengthened
- m4630 (d) RingTwoStage:80 `-1` -> `- 2`: the range of a parameter of the lemma shrinks (or is irrelevant): hypothesis strengthened
- m1597 (g) FairMC:89 `z` -> `<<z, 0>>`: <<z,0>> changes iff z changes

### Hand-written mutants (f), (h): 20

- h3 (h) CounterFair:19 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h5 (h) CounterFair:20 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h12 (h) CounterMC:21 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h31 (h) FairMC2:26 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h33 (h) FairMC2:27 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h38 (h) FairSF2:28 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h40 (h) FairSF2:29 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h44 (h) NotMachineClosed:17 `[][b = TRUE /\ b' = FALSE]_b` -> `[][b = TRUE]_b`: equivalent: b changes once, from TRUE, and <>(b = FALSE)
- h48 (h) NotMachineClosed:18 `<>(b = FALSE)` -> `<>(b = TRUE)`: weaker Cut, so CL is stronger and ~CL weaker
- h52 (h) ProdConsFair:27 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h54 (h) ProdConsFair:28 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h59 (h) ProdConsMC:32 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h61 (h) ProdConsMC:33 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h66 (h) ToggleSF:24 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h68 (h) ToggleSF:25 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h73 (h) TwoCountersMC:22 `[][b = TRUE /\ b' = FALSE]_b` -> `[][FALSE]_b`: Cut(b) becomes unsatisfiable: CL is TRUE, the theorem is vacuously valid
- h75 (h) TwoCountersMC:23 `<>(b = FALSE)` -> `[]<>(b = FALSE)`: equivalent: b never rises again
- h169 (f) SendInt2:45 `/\ x' = z` -> `/\ x' \in {z, z+1}`: x' \in {z,z+1}: SendInt2 is weaker and still implies Spec (z \in Int)
- h177 (f) LossyBatch:17 `[Msg -> {"ok", "lost"}]` -> `[Msg -> {"ok", "lost", "x"}]`: a third fate "x" acts as "lost"
- h187 (f) SendSetUndoEE:15 `{"send", "undo"}` -> `{"send", "undo", "z"}`: the extra prediction "z" is never usable: Pi stays a non-empty constant superset

### Specification definitions: 30

- m4852 (a) AnyEnvironment:9 `grant = TRUE` -> `TRUE`: grant = TRUE is redundant (UNCHANGED otherwise)
- m4166 (a) ClockCountdown:62 `s # 0` -> `TRUE`: a conjunct of the conclusion is weakened
- m4137 (a) ClockCountdown:18 `[]<><<y' = y + 1>>_y` -> `TRUE`: a conjunct of the conclusion is weakened
- m4935 (a) Channel:7 `chan.ack = chan.rdy` -> `TRUE`: initial condition weakened on both sides, unused by the proofs
- m4410 (a) HourEE:18 `WF_<<h, m>>(HM(m)!Next)` -> `TRUE`: a conjunct of the conclusion is weakened
- m4518 (a) HourMin:11 `(m=0)` -> `TRUE`: Init of HourMin weaker; the converse does not use m = 0
- m3846 (a) LossyBatch:20 `fate' \in Fates` -> `TRUE`: a conjunct of the conclusion is weakened
- m4896 (b) AnyEnvironment:53 `\/` -> `/\`: the button never moves: hypothesis strengthened
- m4876 (b) AnyEnvironment:18 `[]` -> `(deleted)`: a conjunct of the conclusion is weakened
- m4767 (a) Visible:11 `out \in Chan` -> `TRUE`: a conjunct of the conclusion is weakened
- m4121 (b) ClockCountdown:18 `[]<><<` -> `<><<`: a conjunct of the conclusion is weakened
- m4403 (b) HourEE:16 `WF_` -> `SF_`: hypothesis strengthened (WF to SF)
- m1203 (b) ProdConsMC:33 `<>` -> `[]`: Cut(b) becomes unsatisfiable (b = TRUE /\ [](b = FALSE)): vacuous
- m4497 (b) SendSet:43 `\in` -> `=`: the same Rcv is used by both specifications
- m1408 (b) TwoCountersMC:19 `WF_` -> `SF_`: IncP is always enabled: WF and SF coincide
- m2919 (b) ToggleSF:25 `<>` -> `[]`: Cut(b) becomes unsatisfiable (b = TRUE /\ [](b = FALSE)): vacuous
- m711 (c) Log:10 `in' \in Data` -> `in' \in Data'`: the primed operand is a constant: same formula
- m641 (c) MinMax1:56 `x' \in Int` -> `x' \in Int'`: the primed operand is a constant: same formula
- m2492 (c) ProdConsFair:17 `Init(m,n)` -> `Init(n,m)`: Init is symmetric in m, n
- m737 (c) Queue:10 `in' \in Data` -> `in' \in Data'`: Data' = Data (constant)
- m4451 (c) SendInt1:18 `x' \in Int` -> `x' \in Int'`: the primed operand is a constant: same formula
- m4455 (c) SendInt1:21 `x' = NotInt` -> `x' = NotInt'`: the primed operand is a constant: same formula
- m4657 (c) RingTwoStage:6 `Slot(hd, i)` -> `Slot(i,hd)`: (hd+i)%N is symmetric
- m4473 (c) SendInt2:50 `z' \in Int` -> `z' \in Int'`: the primed operand is a constant: same formula
- m4883 (d) AnyEnvironment:51 `= FALSE` -> `= TRUE`: the button never moves: hypothesis strengthened
- m4885 (d) AnyEnvironment:51 `= TRUE` -> `= FALSE`: the button never moves: hypothesis strengthened
- m3822 (d) LossyBatch:13 `{}` -> `{0}`: in' = {} is a stuttering step, kept on both sides
- m3309 (d) NotMachineClosed:98 `- 1` -> `- 2`: z' = z-2 is as impossible as z' = z-1 in S
- m3155 (g) CutPoint:23 `t` -> `<<t, 0>>`: <<t,0>> changes iff t changes
- m1742 (g) FairMC:139 `t` -> `<<t, 0>>`: <<t,0>> changes iff t changes

### (j) alpha-collisions: 74

- m4932 AnyEnvironment.HiddenEnv: d->n
- m4905 AnyEnvironment.AnySafe: d->btn
- m4904 AnyEnvironment.AnySafe: d->grant
- m4934 AnyEnvironment.HiddenEnv: d->grant
- m4915 AnyEnvironment.AnyLive: d->btn
- m4933 AnyEnvironment.HiddenEnv: d->e
- m4906 AnyEnvironment.AnySafe: d->e
- m4913 AnyEnvironment.AnyLive: d->e
- m4241 ClockCountdown.Countdown: h->s
- m2427 CounterFair.MachineClosed: b->z
- m3161 CutPoint.Core: x->b
- m3162 CutPoint.Core: x->t
- m1834 FairMC.Aux: c->x
- m4449 HourEE.Converse: w->m
- m4413 HourEE.Refinement: s->w
- m4416 HourEE.Refinement: w->s
- m3898 LossyBatch.Implements: f->fate
- m3904 LossyBatch.Converse: f->fate
- m402 MinMaxProps.LowPropsOpen: ma->m2
- m399 MinMaxProps.LowPropsOpen: mi->m2
- m197 MinMaxRefine.AddRec: h->ma
- m201 MinMaxRefine.DropRec: ma->x
- m157 MinMaxRefine.StepRef: ma->x
- m191 MinMaxRefine.AddRec: mi->ma
- m190 MinMaxRefine.AddRec: mi->h
- m3417 NotMachineClosed.NotMC1: b->z
- m2706 ProdConsFair.Both: x->b
- m2587 ProdConsFair.FromGeneric: y1->q
- m2779 ProdConsFair.MachineClosedWF: g1->y2
- m2705 ProdConsFair.Both: x->y1
- m2578 ProdConsFair.FromGeneric: b->y1
- m2577 ProdConsFair.FromGeneric: b->q
- m2576 ProdConsFair.FromGeneric: b->p
- m1268 ProdConsMC.Core: h2->h1
- m1270 ProdConsMC.Core: h2->b
- m1269 ProdConsMC.Core: h2->t
- m526 QueueLog.AddHistory: q->out
- m544 QueueLog.DropHistory: h->out
- m504 QueueLog.Ref: log->h
- m616 QueueProps.HInvOk: log->pos
- m617 QueueProps.HInvOk: pos->log
- m4688 RingTwoStage.RingRefinement: b->cnt
- m4671 RingTwoStage.RingTyping: cnt->arr
- m4669 RingTwoStage.RingTyping: hd->arr
- m4662 RingTwoStage.RingTyping: reg->hd
- m4661 RingTwoStage.RingTyping: reg->arr
- m3810 SendIntP.Converse: w->z
- m3785 SendIntP.Refinement: w->q
- m3784 SendIntP.Refinement: q->w
- m3783 SendIntP.RemoveProphecy: q->p
- m4689 RingTwoStage.RingRefinement: b->arr
- m3778 SendIntP.AddProphecy: q->p
- m4028 SendSetUndoEE.PredictionStep: r->p
- m4043 SendSetUndoEE.Refinement: u->p
- m4047 SendSetUndoEE.Refinement: w->u
- m4044 SendSetUndoEE.Refinement: p->w
- m4374 StutterPace.Step: b->s
- m4367 StutterPace.Step: a->s
- m4312 StutterPace.Base: r->s
- m2950 ToggleSF.FromGeneric: b->c
- m4045 SendSetUndoEE.Refinement: p->u
- m2960 ToggleSF.FromGeneric: y1->s
- m2953 ToggleSF.FromGeneric: x->g
- m3079 ToggleSF.MachineClosed: x->z
- m2959 ToggleSF.FromGeneric: y1->x
- m2952 ToggleSF.FromGeneric: x->c
- m1488 TwoCountersMC.Core: h2->b
- m4567 TwoStageFIFO.TwoStageTyping: buf->reg
- m4572 TwoStageFIFO.TwoStageRefinement: q->reg
- m4566 TwoStageFIFO.TwoStageTyping: reg->buf
- m4804 Visible.AllVersusExists: r->q
- m4573 TwoStageFIFO.TwoStageRefinement: q->buf
- m4805 Visible.AllVersusExists: r->q
- m4828 Visible.Duality: r->q

### (2j) killed mutant + collision: 7

- z398 TwoStageFIFO.TwoStageTyping: m4553 'Mid(reg, buf)'->'Mid(buf,reg)' & buf->reg
- z369 QueueProps.HInvOk: m593 'L(log,pos)'->'L(pos,log)' & pos->log
- z47 CounterMC.Aux: m773 'Bad(t,c)'->'Bad(c,t)' & c->t
- z383 RingTwoStage.RingTyping: m4643 'Low(reg, arr, hd, cnt)'->'Low(arr,reg, hd, cnt)' & arr->reg
- z370 QueueProps.HInvOk: m593 'L(log,pos)'->'L(pos,log)' & log->pos
- z847 MinMaxRefine.DropRec: m39 'SpecH(mi,ma,h)'->'SpecH(ma,mi,h)' & mi->ma
- z723 QueueProps.HInvOk: m594 'HInv(log,pos)'->'HInv(pos,log)' & log->pos

### (corr) block-wide replacement: 27

- c80 MinMaxProps.LowPropsOpen: m335 'Spec2(mi,ma)'->'Spec2(ma,mi)' x3
- c141 NotMachineClosed.Typing: m3211 'Nat'->'Int' x4
- c27 NotMachineClosed.NotMC5: m3272 'S5(x)'->'TRUE' x2
- c75 MinMaxProps.FairnessH: m347 'NextH(mi,ma,h)'->'NextH(ma,mi,h)' x2
- c33 ProdConsFair.Both: m2482 'y2 = q'->'TRUE' x5
- c177 CounterMC.Aux: m778 '<<x, t, c, b>>'->'<<x, c, b>>' x3
- c31 NotMachineClosed.NotMC2: m3236 'S(x)'->'TRUE' x2
- c29 NotMachineClosed.NotMC3: m3252 'S(x)'->'TRUE' x2
- c72 FairMC.Aux: m1614 'Inw(c,b)'->'Inw(b,c)' x4
- c181 FairMC.Aux: m1616 '<<x, t, c, b>>'->'<<t, c, b>>' x3
- c25 MinMaxProps.HighProps: m329 'LiveProp'->'TRUE' x2
- c90 MinMaxRefine.StepInv: m13 'I2(mi,ma)'->'I2(ma,mi)' x2
- c24 MinMaxProps.HighProps: m330 'SafeProp'->'TRUE' x2
- c34 ProdConsFair.Both: m2480 'LS(y1,y2)'->'TRUE' x5
- c37 ProdConsFair.Both: m2479 'LW(y1,y2) '->'TRUE ' x5
- c180 FairMC.Aux: m1617 '<<x, t, c, b>>'->'<<x, c, b>>' x3
- c184 MinMaxProps.FairnessH: m353 '<<I2(mi,ma)!vars, h>>'->'<<I2(mi,ma)!vars>>' x5
- c88 MinMaxRefine.EnRef: m29 'I2(mi,ma)'->'I2(ma,mi)' x2
- c46 QueueProps.HighProps: m603 'NoInvention'->'TRUE' x2
- c81 MinMaxRefine.StepRef: m20 'I2(mi,ma)'->'I2(ma,mi)' x2
- c174 CounterMC.Aux: m777 '<<x, t, c, b>>'->'<<t, c, b>>' x3
- c62 Chain.VisibleRing: m4733 'Low(reg0, arr0, hd0, cnt0)'->'Low(arr0,reg0, hd0, cnt0)' x2
- c36 ProdConsFair.Both: m2481 '[](b => y1 = p /\\ y2 = q)'->'TRUE' x5
- c38 ProdConsFair.Both: m2483 'y1 = p'->'TRUE' x5
- c63 CounterFair.Sub: m2326 'GNext(u,w)'->'GNext(w,u)' x2
- c45 QueueProps.HighProps: m602 'Delivery'->'TRUE' x2
- c35 ProdConsFair.Both: m2478 'S(y1,y2) '->'TRUE ' x5
