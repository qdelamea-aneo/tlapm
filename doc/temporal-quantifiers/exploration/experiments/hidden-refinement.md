# Experiment 4: hidden internal variables (`\EE`) and `\AA`

Directory: `/home/user/ee-work/experiments/hidden-refinement/`. Runner: `./run.sh File.tla` (both parsers); `./show.sh Name[.sany]` lists the failures of the last run.
Tool: `/home/user/ee-work/run-exp/tlapm`. Times are single runs on a 4-core machine.

## 0. Summary

1. The book's form works as written, with both parsers: `Inner(q) == INSTANCE InnerFIFO`, `FIFO == \EE q : Inner(q)!Spec`, with a nested `INSTANCE Channel` inside and two fairness conditions. All deliverable theorems are PROVED, without `OMITTED`, `AXIOM` or added assumptions (the only assumption is `N \in Nat /\ N > 0` on the constant).
2. **Soundness bug found (section 5).** If a module that `EXTENDS TLAPS` and contains an INSTANCE is itself instantiated, `ENABLED` inside WF/SF is unfolded to `FALSE`, so fairness becomes trivially true. `soundness/STop.tla` derives a contradiction from a satisfiable hypothesis with every obligation green. The deliverables do not use this pattern.
3. The temporal quantifiers cost very little (1 or 2 rule steps per refinement). The effort goes into the usual work: step simulation, ENABLED, and the array/sequence lemmas.

## 1. Results

Example: a bounded FIFO between two handshake channels (Specifying Systems, chapters 3-4).

| Level | Module | Hidden variables | Fairness |
|---|---|---|---|
| `FIFO` | `InnerFIFO`, capacity N+1 | `q` | WF of BufRcv, BufSend |
| `TwoStage` | `InnerTwoStage`: register, then queue of capacity N | `reg, buf` | WF of BufRcv, Transfer, BufSend |
| `Ring` | `InnerRing`: register, then circular array | `reg, arr, hd, cnt` | same |

| Module | Theorem | Status | Obligations | Rule steps | Lines | Default / SANY time |
|---|---|---|---|---|---|---|
| `RefineFIFO` | (a) `Spec => \EE q : Inner(q)!Spec` (variables of the implementation declared) | PROVED | 103 | 1 | 101 | 2.1 s / 4.4 s |
| `TwoStageFIFO` | (b) `(\EE reg, buf : ..) => (\EE q : ..)` | PROVED | 110 | 2 | 115 | 4.7 s / 6.2 s |
| `RingTwoStage` | (b) `(\EE reg, arr, hd, cnt : ..) => (\EE reg, buf : ..)` | PROVED | 194 | 2 | 192 | 8.1 s / 10.1 s |
| `Chain` | (b) `Ring => FIFO`; `Low(reg0,arr0,hd0,cnt0)!Spec => FIFO` | PROVED | 10 | 1 | 14 | 0.7 s / 3.4 s |
| `Visible` | `FIFO => []VisibleType`; `TwoStage => []VisibleType`; `(\AA q : I(q) => []P) <=> (FIFO => []P)`; `(\AA q : ~I(q)) <=> ~(\EE q : I(q))`; `(\EE q : I(q)) <=> ~(\AA q : ~I(q))` | PROVED | 81 | 9 | 74 | 2.7 s / 4.8 s |
| `AnyEnvironment` | (c) `\AA e : Arbiter(e) => Safe`; `\AA e : Polite(e) /\ Arbiter(e) => Responds(e)`; `Button /\ Arbiter(btn) => Safe /\ Responds(btn)`; `(\EE e : Arbiter(e)) => Safe` | PROVED | 48 | 6 | 69 | 0.5 s / 1.8 s |

PROVED means proved with both parsers. Obligations and lines are per module, all theorems and comments included; "obligations" is tlapm's count, trivial ones included. Obligation counts are the same with both parsers.

Last line of the final run, both parsers (tlapm counts the obligations of the module itself, not of extended modules):

    RefineFIFO      [INFO]: All 103 obligations proved.
    HiddenSpecs     [INFO]: All 0 obligation proved.      (definitions only)
    TwoStageFIFO    [INFO]: All 110 obligations proved.
    RingTwoStage    [INFO]: All 194 obligations proved.
    Chain           [INFO]: All 10 obligations proved.
    Visible         [INFO]: All 81 obligations proved.
    AnyEnvironment  [INFO]: All 48 obligations proved.

Backends: SMT (alone, or after ExpandENABLED), LS4 (PTL), and Z3 once, for `%`. The rules need no backend.

Independent check with TLC, `Message = {1,2}`, `N = 2`: the mappings Ring to TwoStage (2624 states) and TwoStage to FIFO (1016 states) hold including liveness, and a state with the array and the register both full is reachable, so the specifications are not vacuous. This is a finite instance, not a proof.

## 2. Proof architecture that worked

1. **One inner module per level**, all variables declared, in the style of the book. Add a name for each enabledness condition: `EnRcv == ENABLED <<BufRcv>>_vars`.
2. **One module of hidden specifications** (`HiddenSpecs`): `High(q) == INSTANCE ..`, `FIFO == \EE q : High(q)!Spec`. It must `EXTENDS TLAPS` (obstacle O2). The proof modules EXTEND it; they do not INSTANCE it (section 5).
3. **Refinement lemma** `ASSUME NEW VARIABLE reg, buf, q PROVE Mid(reg, buf)!Spec /\ [](q = qbar(reg, buf)) => High(q)!Spec`, proved as an ordinary refinement: step simulation action by action, then one PTL step per fairness condition.
4. **Closing**, always the same: in the scope of the low-level eigenvariables restate the lemma for the high-level ones (`BY Refinement, PTL`), then `EEIntro`, then `EEElim`, then `PTL DEF` the names of the specifications.
5. **Transitivity costs one PTL step**: `\EE` formulas are atoms, so mappings are never composed.

**Fairness, exactly what is needed.** For each abstract action A:
- what the abstract condition says: `High(q)!EnRcv => in.rdy # in.ack /\ Len(q) < N+1`, by `ExpandENABLED DEF High!EnRcv, High!BufRcv, High!vars`;
- which concrete action it enables: `TypeOK /\ .. => Mid(reg,buf)!EnRcv`, again by ExpandENABLED, with a hint that the action is not a stuttering step (here `Tail(buf) # buf`, or `cnt - 1 # cnt`);
- if A needs several concrete steps (here the register must first be emptied by Transfer), the leads-to facts as single-step action lemmas; PTL does the WF1/WF2 reasoning without the rules being cited;
- a PTL step with goal `[]<>~En \/ []<><<A>>_vars`, citing `DEF Mid!Spec, Mid!EnRcv, ..`.

ENABLEDrules and ENABLEDaxioms were not needed.

## 3. The two parsers

- All deliverables passed with both parsers without any parser-specific change. SANY adds about 1 to 3 s of start-up time.
- To get there I respected SANY's rule on names from the start: bound names of an `\EE` in scope are not reused as eigenvariables (`r, b` in `RingRefinement`; `reg0, ..` in `Chain`).
- Difference: an illegal witness `[](p = x')` is refused by SANY as a level error of the whole module; the default parser accepts the module and the rule EEIntro refuses the step.
- Upstream #385: the five variants of the usability study (`probes/i385`: plain, unnamed theorem, named theorem before or after the definitions, `EXTENDS TLAPS`) now expand definitions correctly with both parsers. The one failure left in each is the raw-WF limit, O1.

## 4. Obstacles

| # | Wanted | What happened | Workaround | Kind |
|---|---|---|---|---|
| O1 | Relate `Inner(q)!Spec` to `WF_vars(Inner(q)!A)` or `ENABLED <<Inner(q)!A>>_vars` written by the client | PTL fails: in an instance ENABLED is already expanded to an internal form (`probes/P1.tla`, D3 and D6; known, F8). It hit `TwoStageFIFO` in the PTL steps, far from the cause | A definition `En == ENABLED <<A>>_vars` in the inner module. **It requires editing the inner module.** | BACKEND limit |
| O2 | A module of specifications without `EXTENDS TLAPS` | With WF in the instantiated module: `Operator "EnabledWrapper" not found`; ExpandENABLED then fails with `Expr.Anon: 4` in all client modules (`probes/noTLAPS`) | `EXTENDS TLAPS` in the module that contains the INSTANCE | Missing backend support, bad message |
| O3 | Cite the two refinement theorems through `R == INSTANCE RingTwoStage` | `R!Ring` and `Ring` are different atoms for PTL. Bridging them with EEElim/EEIntro is refused for `Ring => R!Ring` and `F!FIFO => FIFO` because of the bug of section 5 (`probes/ChainInst.tla`) | EXTENDS, hence globally distinct lemma names (`RingTyping`, `TwoStageTyping`) | Side-condition incompleteness, same cause as the bug |
| O4 | Reuse (a) for (b) | A theorem about declared variables cannot be used for eigenvariables (known, F5). The same proof was written twice, with and without parameters | Write the parametrised version only, and get the declared case by EEIntro, as `VisibleRing` in `Chain` does in two lines | Missing RULE (instantiation of a proved theorem) |
| O5 | `reg # << >>` in one fact and `reg = << >>` in another | PTL failed without explanation; the two fairness steps passed once `#` was replaced by `~(..=..)` | Write `~(reg = << >>)` in facts for PTL | Ergonomics |
| O6 | `USE DEF` once | Not inherited through EXTENDS; must be repeated for `Low!InChan!Send` etc. in each module | Repeat | Ergonomics |
| O7 | `(hd + i) % N` | SMT needed explicit instances of a case-split lemma (`SlotVal`) in `GetQueue` | Four extra steps | BACKEND limit |
| O8 | Parametrised lemma cited alone (`BY Typing`) | Not usable; needs `BY Typing, PTL` and identical variable names | Same names in all lemmas | Ergonomics (known, F1) |

The rule shapes themselves never got in the way: every refusal seen on a true statement comes from the bug of section 5.

## 5. Soundness problem: ENABLED unfolded to FALSE

**Fact.** Files in `soundness/`, green with both parsers.

    SInner:  Flip == x' = ~x /\ q' = q
             Fair == x \in BOOLEAN /\ q = FALSE /\ [][Flip]_<<x,q>> /\ WF_<<x,q>>(Flip)
    SMid:    EXTENDS TLAPS     I(q) == INSTANCE SInner     H == \EE q : I(q)!Fair
             THEOREM Live == H => []<><<TRUE>>_x                    (correct, 15/15)
    STop:    EXTENDS TLAPS     R == INSTANCE SMid
             BadRule == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x,v>>) => R!H    BY .., EEIntro
             Absurd  == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x,v>>) => FALSE  (39/39)

**Counter-model:** x = TRUE and v = FALSE forever. It satisfies the hypothesis of `Absurd`; `H` is false of it, because the flip is always enabled and never taken.

**Cause.** The instance represents ENABLED by the operator `EnabledWrapper`, which the module TLAPS defines as `FALSE`. The rule checker refuses to unfold that name (`src/expr/e_tquant.ml`, `unfold`, line 145: `nm.core = enabled_wrapper`), but when a module that extends TLAPS is instantiated the name becomes `R!EnabledWrapper`, the test misses it, and the condition becomes `<>[]FALSE => ..`. `CdotWrapper` is tested by the same line; I did not try to exploit it.

**Two routes, of different status:**

| Route | User must write | Baseline tlapm | Files |
|---|---|---|---|
| Rule EEIntro | nothing unusual | not applicable: new with the rules | `STop` (`BadRule`), `noTLAPSmid/MTop3` |
| PTL alone | `DEF R!EnabledWrapper` (or `DEF EnabledWrapper` if the middle module does not extend TLAPS) | **already unsound**: `MTop` is proved | `MTop`, `noTLAPSmid/MTop4`, `STop` (`BadPTL`) |

The rule route matters more: the user never sees the internal name, and instantiating a module that defines `FIFO == \EE q : Inner(q)!Spec` is natural.

**Not affected** (controls that fail, as they should): one level of INSTANCE (`MDirect`), also when the inner module extends TLAPS (`LTop`). With a middle module that does not extend TLAPS, the rule refuses with "the internal operator EnabledWrapper cannot be unfolded" (`noTLAPSmid/MTop2`, `Bad2`). The deliverables use one level of INSTANCE plus EXTENDS only.

**Suggested fix, not tested.** Compare the last component of the name after `!`, or better resolve the wrappers to the internal opaque form when a module is instantiated, so that no reference to the TLAPS definition remains. The second option would also close the PTL route and probably O2 and O3.

## 6. Negative controls

All fail, in `negative/`. The two parsers fail on the same number of obligations, except `NegFuture`, which SANY does not parse. "TLC" means that TLC gives a counterexample to that mapping for N = 2.

| Module | False or illegitimate claim | Where it fails |
|---|---|---|
| `NegMapping` | mapping `qbar = buf` forgets the register (TLC) | 3 of 110: simulation of BufRcv, of Transfer, and the enabledness step `<1>11` |
| `NegFairness` | no WF on Transfer; the message stays in the register (TLC) | 2 of 110: exactly the two fairness steps `<1>18`, `<1>19` (PTL). Safety stays green |
| `NegCapacity` | abstract capacity N instead of N+1 (TLC) | 1 of 110: simulation of BufRcv |
| `NegScope` A, B, C | hidden variable used in the visible property: conclusion about another variable, lemma about a declared variable, conclusion about an outer eigenvariable | EEElim refuses all three |
| `NegFuture` A, B | witness `x'`, directly and hidden in a definition | default: EEIntro, "must be a state function .. but it is an action-level expression"; SANY: "[] followed by action not of form [A]_v" |
| `NegFuture2` C, D | `[](p = x) /\ [][p = x']_x` with x flipping forever: guarded equation `[][p = x']_x` as witness; honest witness x | C: EEIntro refuses the form; D: the action step fails |
| `NegAll` 1 | `\AA e : Arbiter(e) => Responds(e)` without the assumption on e | PTL step fails |
| `NegAll` 2 | AAIntro from a fact about a declared variable | AAIntro refuses |
| `NegAll` 3 | capture: `\EE d : [](d # d)` from `\AA e : \EE d : [](d # e)` | AAElim refuses |
| `NegAll` 4 | AAElim at the state function `~btn` | AAElim refuses. The formula itself is valid; this is a documented restriction |

In `NegScope`, `NegFuture` and `NegFuture2` C the lemma given to the rule is `OMITTED` on purpose, to test the rule alone. `NegFuture` A and B are not false statements (they ask for a prophecy variable); only the witness is illegal.

## 7. What a user would need next

1. The fix of section 5, with `STop`, `MTop` and `MTop3` as regression tests that must fail.
2. PTL recognising `WF_v(I(q)!A)` and `ENABLED <<I(q)!A>>_v` of an instance, so that inner modules need no `En` definitions (O1).
3. Instantiation of a proved theorem about declared variables for eigenvariables (O4).
4. A clear message when the module containing the INSTANCE does not extend TLAPS (O2), and `#` read as `~ =` by PTL (O5).

Not examined: SF, hiding under a refinement that needs history or prophecy variables, open-system (assume/guarantee) composition of two components with hidden variables.
