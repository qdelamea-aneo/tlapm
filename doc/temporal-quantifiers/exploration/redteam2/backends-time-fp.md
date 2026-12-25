# Red team, round 2, lens 3: backends on obligations with \EE, time flags, fingerprints

Tree 7251840d, binary `run-audit2`. Scratch: `/home/user/ee-work/redteam2/backends-time-fp/` (repros of the findings in `findings/F1`, `F2`, `F3`).
Runner: `./run.sh run-audit2 DIR Mod...` (`SANY=1` adds `--parser sany`), always with `--cleanfp` in a fresh directory.
Tags: [RUN] observed, [READ] from the code, [ARG] hand argument.

**Result: 3 soundness holes, all in the time flags `Always` / `Now`, all present in upstream.** F1 is reachable with SANY.
With the default parser and the new rules, F1 gives a complete proof of `THEOREM FALSE` (no OMITTED, no axiom, 20/20 obligations).
No hole was found in the atoms of coalescing, in nested sequents as such, or in the fingerprints.

Baseline caveat: `run-main` is the upstream *binary*, but its `stdlib` link points to `/home/user/tlapm/library`, which now holds the *branch's*
library (it has no `EnabledWrapper`, hence bogus errors "Operator EnabledWrapper not found"). For every "upstream" claim here I used
`mainfix/tlapm`: the same binary with the library of 342a7440. Other lenses that compare with `run-main` should check this.

## 1. Findings

### F1 (SOUNDNESS, SANY: yes, UPSTREAM: yes). Time flags of nested hypotheses are not recomputed after INSTANCE substitutes for a constant
`findings/F1`: `MD.tla` + `F1c.tla` (smallest), `MC.tla` + `InstTime5.tla`, `MB.tla` + `SanyClock.tla`, `MB.tla` + `ProvesFalse.tla`.

    ---- MODULE MD ----                                       ---- MODULE F1c ----
    CONSTANTS c                                               EXTENDS TLAPS, Integers
    THEOREM L == ASSUME ASSUME c = 1 PROVE FALSE              VARIABLES x, y
                 PROVE ~(c = 1)  OBVIOUS                      I == INSTANCE MD WITH c <- x
                                                              THEOREM (x = 1) => <>[](x = 1)  BY I!L, PTL

Command: `cd findings/F1; /home/user/ee-work/run-audit2/tlapm --cleanfp --toolbox 0 0 [--parser sany] F1c.tla`.
Output: `All 3 obligations proved`, the same with SANY, and the same for upstream with both parsers.

Counter-model: x = 1, 0, 0, 0, ... Then `x = 1` holds, `<>[](x = 1)` does not. `MD!L` is valid, and the substitution is legal: MD is a
constant module, so a state function may replace `c`.

| Module | Statement proved | Default | SANY | Upstream |
|---|---|---|---|---|
| `F1c` (also `F1b`, `F1d` unnamed INSTANCE, `F1e` with `c <- x+1`) | `(x = 1) => <>[](x = 1)` | proved | proved | proved, both parsers |
| `InstTime5` | `x = 1 => (y = 1 \/ <>[](x = 1))` | proved | proved | proved, both parsers |
| `SanyClock` | `~((h = FALSE) /\ [][h' = ~h]_h /\ []<><<h' = ~h>>_h)` for a module variable h (false: FALSE, TRUE, FALSE, ...) | proved | proved | proved, both parsers |
| `Clos3` | `\AA v : (v = 1) => <>[](v = 1)` | proved | step with `Q(v)!L` fails | no rules |
| `ProvesFalse` | `FALSE`, from EEClock and EEElim | **proved, 20/20** | step with `Q(h)!L` fails | no rules |
| `Par7` | as InstTime5, with `I(a, b) == INSTANCE ...` | proved | not proved | assertion failure |

`SanyClock` contradicts EEClock, which proves `\EE t` of the same formula. I did not get `THEOREM FALSE` itself with SANY: the lemma needs
an instance for a `NEW VARIABLE`, and the SANY front-end drops the argument in `Q(h)!L` (the obligation shows `Q!L`).

Cause [READ, confirmed by the LS4 input].
- `E_anon.anon_sg#hyp` computes the time of a hypothesis when module MD is anonymised. There `c` is a constant, so `c = 1` and the sequent
  `ASSUME c = 1 PROVE FALSE` are constant and get `Always`.
- INSTANCE rewrites the expressions (`M_subst.app_modunits`, `E_subst.app_hyp`) and copies the flag: `Fact (e, us, tm) -> Fact (app_expr s e, us, tm)`.
- `M_elab.normalize` anonymises the instantiated theorem again, but `E_anon#hyp` recomputes only a flag `NotSet`.
- `Pltl.box_assumptions` then boxes these hypotheses. LS4 receives `[] ( []( []X => FALSE ) => ~X )`, where the theorem says `(X => FALSE) => ~X`.
Boxing a direct hypothesis of a cited theorem only weakens the theorem. Boxing a hypothesis of a hypothesis (positive polarity) strengthens it.

Suggested fix: when a substitution is applied to a module body, reset every time flag inside sequents (to `NotSet`, so that
`E_anon#hyp` recomputes it after the definitions have been processed, or to `Now`). Resetting to `Now` is always sound here for
nested hypotheses, because `Now` means "no box". Add `F1c`, `InstTime5` and `SanyClock` as soundness tests.

### F2 (SOUNDNESS, SANY: no, UPSTREAM: yes). A definition made by INSTANCE in a DEFINE step keeps its "constant" mark
`findings/F2`: `MC.tla` (`P == c = 1`, `Q(z) == z = c`), `DefInst1.tla`, `DefInst2.tla`.

    J0 == INSTANCE MC WITH c <- 1, d <- 1        \* only to load MC
    THEOREM x = 1 => [](x = 1)
    <1> DEFINE I == INSTANCE MC WITH c <- x, d <- y
    <1>1. ASSUME I!P PROVE []I!P  BY <1>1, PTL
    <1> QED BY <1>1 DEF I!P

Observed: `All 5 obligations proved` (branch and upstream). Counter-model: x = 1, 0, 0, ...
With SANY the module is accepted by SANY, but tlapm stops with `Module "" unknown` for any INSTANCE in a DEFINE step (upstream too).
Fixing that limitation would open this hole for SANY.

Cause [READ]. `Expr.Constness.const_visitor` decides whether `Ix n` is constant from the property `isconst` on the body of the
definition in the context. For a module-level INSTANCE, `M_elab.normalize` recomputes it (`const_visitor#defn`); that is why the
same attack at module level fails (`b1/InstTime2`, `InstTime3`). `M_elab.anon#defns`, used for DEFINE steps, does not: the body of `I!P`
keeps `isconst = true` from MC. So `compute_time (I!P)` is `Always`, and the assumption is boxed.
Suggested fix: apply `const_visitor#defn` to the definitions produced in `anon#defns`; or remove the property during substitution.

### F3 (SOUNDNESS, low; SANY: no, UPSTREAM: yes). `NEW c \in S` where S is a temporal formula
`findings/F3/Dom1.tla`: `THEOREM ASSUME NEW c \in [](x = 0) PROVE [](c \in [](x = 0))  BY PTL` gives `All 2 obligations proved`.
Counter-model: x = 1, 0, 0, ..., in an interpretation where the unspecified `c \in FALSE` is true and `c \in TRUE` is false.
SANY rejects the module (level of the domain).
Cause: `Pltl.expand_domains` gives the hypothesis `c \in S` the time `compute_time S`. Closure under suffixes is a notion for formulas; for the value of a
set, only constancy justifies `Always`. Fix: test that S is constant (level 0), or call `compute_time` on `c \in S`.

### CRASH, COMPLETENESS, DOC
No new crash and no completeness regression found (section 3).

## 2. What held

**Atoms (a).** [READ] `Coalesce.add_expr` is injective up to bound names, and `binder` prevents a symbol from leaving the scope of a flexible variable or a
declared operator it depends on. [RUN] No false theorem in `b3`, `b8`, `b11`: arguments x and y with `x = y` under `\EE` (hidden and visible definitions, inside a
function, LET), swapped constants, a bound constant with a state-dependent domain, commutation of `[]` / `<>` with `\AA` / `\EE` over bounded
quantifiers, records, two hidden definitions with one name in nested steps, a prime over a defined `ENABLED` operator, WITNESS with a flexible term
(`Unprimable`). Backends: default chain, PTL, Zenon, Isabelle.
[ARG] `[]\AA x : F` and `\AA x : []F` are equivalent for every F, by the two facts quoted in `e_temporal_props.ml`; dually for `<>` and `\EE`.

**Nested sequents (b).** Fuzzer `fuzz/fz2.py`: 6000 theorems with sequents as hypotheses (depth up to 3; NEW VARIABLE / NEW; primes, ENABLED, [], <>, \EE),
checked with SMT, Zenon and PTL against models on short lassos. 154 proved, none has a counter-model. The first version of the
model checker gave 8 false alarms (nested variables could not change more often than x, y); one was checked by hand, and the 1000 theorems of those
seeds were run again with the corrected checker: 0.

**Time (c).** [ARG] Each case of `box_closure` is correct for both polarities, including `\EE` and `\AA`; what it does not know (IF, CASE, quantifiers, hidden
definitions, `-+->`) is `Now`. The clause of `cited_time` for a Proof name in a Now scope is correct given a correct constancy test (F2 is the exception).
[RUN] Fuzzer `fuzz/fz.py`: proofs with nested steps, SUFFICES, CASE, PICK, HAVE, hidden definitions, []/<>/~>/WF/SF/\EE/\AA. 58595 obligations,
3864 steps completely proved, none invalid. Rule steps in Now scopes cited under [] (`b10`, 8 modules): not proved.
ENABLEDrules under an action-level assumption hidden by 14 proof structures (`b5`): not proved.

**INSTANCE (b6, b7).** The new level check rejects the 8 modules with a non-constant theorem on a constant parameter; upstream proves 5 of the 8 (`K1`, `K3`-`K6`; `K3` states only TRUE).

**Fingerprints (d).** 13 pairs valid / false sharing one cache gave the same verdict as a clean run on the second version (`fppair.sh`, `fp/`; pair `k` did not parse
and pairs `a`, `c` had a first version that was not proved, so they show nothing).
Pairs cover: CONSTANT / VARIABLE, level and substitutivity of a hidden definition, domain, hidden constant / state body, EXCEPT, assumption with
and without [], variable of a hypothesis, DEF body, AutoUSE, rule results, LET body, user pragma.
Fuzzer `fuzz/fzfp.py`: 11846 theorems and mutants; 182 groups of different texts with one fingerprint, all with equal validity.
[READ] Results are looked up per prover, so an LS4 result is not reused for SMT.

**Five instructive failed attacks:** `b1/InstTime2` (F2 at module level), `b9/F1g` (F1 without INSTANCE: flags are right), `b8/Unp1` (prime over a WITNESS term),
`b3/PrDef2` (prime over a defined ENABLED), `b10/Rt3` (rule step in a Now scope, then PTL).

## 3. Regressions (e): upstream binary against run-audit2

| Module (examples/) | Upstream proved/total | Branch proved/total | Remark |
|---|---|---|---|
| ByzPaxos/Consensus | 49/49 | 49/49 |  |
| ByzPaxos/VoteProof | 779/788 | 780/788 | one more on the branch (time-out in upstream) |
| ByzPaxos/BPConProof | 1167/1177 | 1174/1177 | 7 more on the branch (time-outs in upstream, machine also running the fuzzers) |
| paxos/Paxos | 304/304 | 304/304 |  |
| SimpleEventually | 18/18 | 18/18 |  |
| SimpleEventuallyInt | 52/52 | 52/52 |  |
| CountDown | 31/31 | 31/31 |  |
| Euclid | 37/37 | 37/37 |  |
| SimpleMutex | 59/59 | 59/59 |  |
| Peterson | 71/71 | 71/71 |  |
| SumAndMax | 34/34 | 34/34 |  |
| BubbleSort | 45/45 | 45/45 |  |
| EWD840 | 209/209 | 209/209 |  |
| two_phase/TwoPhase | 15/15 | 15/15 |  |
| TPCommit/TCommit | 6/6 | 6/6 |  |
| TPCommit/TwoPhase | 13/13 | 13/13 |  |
| Allocator | 123/123 | 123/123 |  |
| Dekker/Dekker | 504/504 | 504/504 |  |
| Channel/BoundedBuffer | 204/204 | 204/204 |  |
| TPCommit/PTCommit | 6/6 | 6/6 |  |
| TPCommit/PTwoPhase | 20/20 | 20/20 |  |
| AtomicBakery | 102/108 | 100/108 | lines 290, 311: SMT time-out at 5 s, see below |
| Bakery | 70/76 | 70/76 | lines 337, 378: Z3 time-out at 60 s, see below |
| AtomicBakeryWithoutSMT | 471/471 | 471/471 |  |

AtomicBakery line 290 and Bakery line 378 failed on the branch in three full runs and were proved by upstream in two. This is not a change of the logic:
run alone (`--toolbox 290 290`, `378 378`), both binaries prove them (1.3 s and 2.3 s; 41 s and 40 s), and the Z3 inputs differ only in comments and in the
name of one symbol (`dbgrun/smt/`). In an earlier full run on a loaded machine both sides failed the same 8 and 11 obligations.

No obligation is provable by upstream only, up to these time-outs near the limit.

## 4. Not covered
- THF / Zipperposition, SPASS, E, cvc5, veriT, Yices (not installed): the `elim_flex` change in `thf.ml` was only read.
- Isabelle in the fuzzers (only in hand-written modules).
- STATE / ACTION / TEMPORAL operators in the fuzzer of nested sequents (4 hand-written modules, `b3/NVar*`).
- `-C`, `--stretch`, `--safefp`, damaged or hand-made fingerprint files; fingerprints shared between the two parsers.
- ENABLEDaxioms / ENABLEDrewrites / LevelComparison beyond a few hidden-definition cases; the rules themselves (other lenses).
- `THEOREM FALSE` with SANY from F1.
