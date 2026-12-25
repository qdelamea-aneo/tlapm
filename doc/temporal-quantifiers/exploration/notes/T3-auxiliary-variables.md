# T3 — "Auxiliary Variables in TLA+" (Lamport & Merz, 27 May 2017)

Conventions
- Source: `/home/user/biblio/auxiliary-variables.pdf` / `.txt`. "p.N" = printed page number (PDF page = N+2). `txt:L` = line in the .txt.
- Formulas of pp.13-18, 22-25, 39-46 were checked against the PDF rendering; the rest was read in the .txt only (glyphs there are legible; no doubtful formula found).
- `\EE` is the bold E. `^a` superscript = spec augmented with a.
- **[PAPER]** = stated by the paper. **[MINE]** = my derivation or observation, NOT in the paper. **[TLC]** = I confirmed it on a small model (files in `/home/user/ee-work/aux-specs/side-condition-tests/`).
- PMS = "Prophecy Made Simple", used for cross-checks only.

## 0. What matters most to a designer

1. The paper contains **no soundness proofs and no completeness theorem**. p.3: "We hope that a future paper will present the basic ideas in a language-independent way and will contain soundness and completeness proofs." Only two results are numbered theorems (History, Subaction Equivalence), both unproved. The prophecy and stuttering rules are prose claims.
2. History: only *syntactic* hypotheses. Prophecy / stuttering: syntactic shape **plus** semantic conditions of the form `Spec => [][action formula]_vars` (and one constant formula for stuttering).
3. **Taken literally, the printed conditions are not sufficient.** Missing side conditions (sect. 8): `Pi # {}`; `Dom` a function of `vars`; no primes in `initVal` for PreStutter; no `h'` in `exp_A` (and `h` unprimed is allowed, which Theorem 1 forgets to say); Theorem 2 needs Inv to be an invariant of the *safety* part. The natural counterexamples for Pi, Dom, initVal and Theorem 2 are confirmed with TLC. A tool that implemented the printed conditions verbatim as a rule would prove false theorems.
4. All three rules can be written as schemas with operator parameters if the disjunctive representation is folded into `\E k : A(k)`. Then freshness and "h' does not occur" come from binding and parameter levels, *provided* the tool enforces capture avoidance, levels, and that arguments are not put under prime/ENABLED (sect. 7).

## 1. General notion of auxiliary variable

**Meaning of \EE** (2.2, p.5) [PAPER]: "A behavior sigma satisfies \EE v : F iff there exists a behavior tau satisfying F such that tau is identical to sigma except for the values its states assign to v. **The precise definition is more complicated because a temporal formula of TLA+ may neither require nor prohibit stuttering steps**, but we will use the approximate definition for now."
- [MINE] The approximate definition is enough for history and prophecy variables, but **wrong for stuttering variables**: `Spec => \EE s : Spec^s` holds only because tau may have extra stuttering steps. Any semantic justification or translation of \EE must use the stuttering-closed definition.

**Properties of \EE used by the paper**
- v not in F: `(\EE v : F) <=> F` (p.5).
- `\EE min, max : S` abbreviates `\EE min : (\EE max : S)`, and the order can be swapped (p.9).
- To prove `(\EE y : S1) => G` with y not in G, it suffices to prove `S1 => G` (pp.10-11: \EE elimination).
- h not in G: `(\EE h : F) /\ G <=> \EE h : (F /\ G)` (p.19, step 2).
- Congruence: equivalents can be replaced under \EE (p.13, p.19).
- Refinement mapping = \EE introduction: `S1 => S2 WITH z <- zbar` gives `S1 => \EE z : S2` (pp.11-13).

**Definition expansion** (pp.6-8) [PAPER]: `\EE y : Spec` with y already declared is illegal TLA+. The paper takes `\EE y : Spec` as an abbreviation of `\EE y : [[Spec]]`, `[[.]]` being complete definition expansion, with bound identifiers of definitions renamed to unique ones ((2.2)-(2.4): naive expansion of `NotUnique(i) == \E i : i # a` yields FALSE from a true theorem). "Appears in exp" always means "appears in [[exp]]" (p.17).
- p.6-7: `\EE y : Spec` is best written through another module that instantiates; "there's little reason to do it since the TLA+ tools cannot check specifications written with \EE. **(The TLAPS proof system may eventually be able to reason about it.)**"

**Refinement in general** (2.5, pp.12-13) [PAPER]. x external, y internal of Spec1, z internal of Spec2. To show `(\EE y : Spec1) => (\EE z : Spec2)`:
- direct: `Id == INSTANCE Mod2 WITH z1 <- z1bar, ...` and `THEOREM Spec1 => Id!Spec2`;
- if no mapping exists: find `Spec1^a` with `\EE a : Spec1^a` **equivalent** to Spec1, then show `\EE y,a : Spec1^a` implements `\EE z : Spec2`, "since \EE y,a : Spec1^a equals \EE y : \EE a : Spec1^a which is equivalent to \EE y : Spec1". The zbar may now mention a.

**What a proof really needs** [MINE]: only `Spec1 => \EE a : Spec1^a`. Derivation:
```
1. Spec1 => \EE a : Spec1^a             auxiliary-variable rule
2. Spec1^a => Spec2[z <- zbar(x,y,a)]   ordinary TLAPS refinement
3. Spec1^a => \EE z : Spec2             \EE intro on 2
4. (\EE a : Spec1^a) => \EE z : Spec2   \EE elim on 3; a NOT free in \EE z : Spec2
5. Spec1 => \EE z : Spec2               1, 4
6. (\EE y : Spec1) => \EE z : Spec2     \EE elim on 5; y NOT free in \EE z : Spec2
```
The converse `(\EE a : Spec1^a) => Spec1` follows from `Spec1^a => Spec1`, an ordinary action implication (`Next^a => Next`, or `UNCHANGED vars` for stuttering) plus \EE elim. It needs no new rule. "Recovering properties": to prove `Spec1 => P` with a not in P, use 1 and `Spec1^a => P`.

PMS p.12-13 states what must hold: AV1 (behaviours of IS^a satisfy IS) and AV2 (from any behaviour of IS we get one of IS^a "by adding stuttering steps and assigning new values to the variable a"); for history and prophecy the stronger AX (no added steps).

**Canonical form** (pp.3-4) [PAPER]: `Init /\ [][Next]_vars /\ L`. "An auxiliary variable is added by modifying the safety specification, but leaving the liveness condition unchanged."

## 2. Disjunctive representation (3.2, pp.15-17) — shared by all rules

[PAPER] "A disjunctive representation of a formula N is a way of writing N in terms of subactions A1,...,Am using only the operators \/ and \E k \in K." Each subaction has a **context** `<<k; K>>`: the tuple of bound identifiers of the quantifiers whose scope contains A, with their bounds. `\E<<i,j;S,T>>` abbreviates `\E i \in S, j \in T`; likewise \A. Empty context: `\A<<;>> : F` is F. The representation is not unique (36 for the example (3.1)); Next itself is always one.
- Unbounded quantifiers are fine: treat as bounded by Omega with `e \in Omega` TRUE (fn 4, p.17).
- Inner bounds K may depend on outer identifiers and on state (`\E i \in Readers : \E j \in 1..Len(rstate[i]) : ...`, p.61).
- [MINE] Soundness uses only that \/ and \E are monotone. **Every** disjunct must be transformed, otherwise the auxiliary variable is unconstrained on that disjunct.

## 3. History variables (sect. 3)

**Theorem 1 (History Variable)**, p.17, verbatim (checked on PDF):
> Let Spec equal `Init /\ [][Next]_vars` and let Spec^h equal `Init^h /\ [][Next^h]_vars^h`, where:
> - Init^h equals `Init /\ (h = exp_Init)`, for some expression exp_Init that may contain the specification's (unprimed) variables.
> - Next^h is obtained from Next by replacing each subaction A of a disjunctive representation of Next with `A /\ (h' = exp_A)`, for some expression exp_A that may contain primed and unprimed specification variables, identifiers in the context of A, and constant parameters.
> - vars^h equals `<<vars, h>>`
>
> Then Spec is equivalent to `\EE h : Spec^h`.

"The hypotheses of this theorem are purely syntactic ones" (p.17).

**Omission in the theorem**: the bullet for exp_A does not list `h`. The prose p.15 does: "each expression exp_A can contain the spec's variables, both primed and unprimed, **and h (unprimed)**", and the paper's own example `h' = h \cup {x}` needs it. PMS p.15 has the correct list. Exact conditions [MINE, from both texts]:
- h does not occur in [[Init]], [[Next]], [[vars]], nor in L; h fresh.
- [[exp_Init]]: state level, h absent.
- [[exp_A]]: action level; h allowed unprimed; **h' forbidden**, including hidden ways to prime h (`UNCHANGED h`, `(e)'` with h in e, an operator argument that gets primed). With `h' = IF h' = 0 THEN 1 ELSE 0` the action is unsatisfiable and Spec^h only stutters.

**Why it is sound** [MINE; same construction as PMS p.14]: define h_0 = exp_Init(s_0). At step i, if vars is unchanged take h_{i+1} = h_i; otherwise Next holds, choose a disjunct and context values that hold and set h_{i+1} = exp_A(s_i, s_{i+1}, h_i). If several subactions hold, any may be chosen (PMS p.15). No finiteness, no stuttering insertion. Converse: Next^h => Next, and `UNCHANGED <<vars,h>>` => `UNCHANGED vars`.

**Theorem 2 (Subaction Equivalence)**, p.18, verbatim:
> Let A be a subaction with context <<k;K>> in a disjunctive representation of the next-state action of a specification Spec with tuple vars of variables, let Inv be an invariant of Spec, and let B be an action satisfying:
> (3.2) `Inv => \A<<k;K>> : A <=> B`
> Then Spec is equivalent to the specification obtained by replacing A with B in the next-state action's disjunctive representation.

"Formula (3.2) is an action formula, so it can be proved with TLAPS but cannot be checked with TLC." Needs no \EE at all; TLAPS can do it today. See gap G4 for liveness.

**Liveness** (3.5, pp.19-20): for `Init /\ [][Next]_vars /\ L`, add h to the safety part, conjoin the same L. Justification is a 3-step proof using `(\EE h : F) /\ G <=> \EE h : (F /\ G)` for h not in G. Result `InitH /\ [][NextH]_varsH /\ WF_vars(Respond)` is "unusual" (fairness on something that is not a subaction of NextH) but not "weird": since Respond is enabled iff RespondH is, and a NextH step is Respond iff RespondH, it equals (3.3) `InitH /\ [][NextH]_varsH /\ WF_varsH(RespondH)`. "In general ... replacing a fairness requirement on a subaction A by the same fairness requirement on A^h produces a specification equivalent to Spec^h."
- [MINE] Do not bake (3.3) into a rule: use the L-unchanged form. Going to (3.3) needs ENABLED reasoning and the claim "a NextH step is A iff A^h" is delicate when subactions overlap (a Next step can satisfy both A and B while h' follows exp_B). UNCERTAIN in that case.

**Same rule, second use** (p.19): a history variable can also be added just to *state* a property (e.g. "action X happens before Y") as an invariant.

## 4. Prophecy variables (sect. 4)

### 4.1 One prediction (4.1-4.2, pp.20-25)
Condition: (4.1) `A => (\E i \in Pi : Pred_A(i))` "for some expression Pred_A(i) and **constant set Pi**".
Construction:
- Init^p = `Init /\ (p \in Pi)`
- (4.6) `A^p == A /\ Pred_A(p) /\ Setp_A`, with (4.7) Setp_A one of (a) `p' = p` or (b) `p' \in Pi`, "where possibility (a) is allowed only if Pred_A(p) is the expression TRUE".
- [][Next^p]_<<vars,p>>
Several subactions may be predicted: p then predicts the next step that is an A1 or A2 or ... step (p.24).
With contexts and reachability:
- (4.8) `\A<<k;K>> : A => (\E i \in Pi : Pred_A(i))`
- (4.9) **`Spec => [][\A<<k;K>> : A => (\E i \in Pi : Pred_A(i))]_vars`**

fn 5 p.25: "Formula (4.9) does not imply that (4.8) is true for stuttering steps that are allowed by A. It can be shown that this doesn't matter, and condition (4.9) is strong enough." [MINE: correct, on such a step take the `UNCHANGED <<vars,p>>` alternative.]
Pred_A must not be defined in terms of p: "we defined PredSend before the declaration of p to ensure that PredSend is not defined in terms of p" (p.23). It may contain primed spec variables (`PredSend(i) == x' = i`).
Conclusion [PAPER, prose]: `\EE p : Spec^p` equivalent to Spec.

### 4.2 Arrays (4.3, pp.25-30)
p in `[Dom -> Pi]`, Dom a state function that may change.
- (4.10) `A^p == A /\ Pred_A(p) /\ (p' \in NewPSet_A)`
- (4.11) `Spec => [][\A<<k;K>> : A => (\E f \in [Dom -> Pi] : Pred_A(f))]_vars`
Example SendSetUndoP: Dom = y; Choose: `{f \in [Dom' -> Pi] : \A d \in Dom : f[d] = p[d]}`; Send: `Pred = (p[x'] = "send")`, NewPSet `{[d \in Dom' |-> p[d]]}`; Undo(S): `\A d \in S : p[d] = "undo"`. General case: DomInj_A = `[d \in Dom \cap Dom' |-> d]` (p.33).

### 4.3 Arbitrary data structures (4.4, pp.30-36): the general rule
"The most general ones that we consider. We propose them as the standard way of defining prophecy variables in TLA+." Sequences, sets/arrays and single predictions are special cases (single: Dom a one-element constant set; or Dom switching between {} and {"on"} to defer the prediction, p.30).

For each subaction A supply `Pred_A(_)`, `PredDom_A`, `DomInj_A` (may contain primes and context identifiers). Module `Prophecy` (constant module, CONSTANTS Pi, Dom, DomPrime, instantiated `WITH DomPrime <- Dom'`):
```
PartialInjections(U,V) == LET PartialFcns == UNION {[D -> V] : D \in SUBSET U}
                          IN {f \in PartialFcns : \A x,y \in DOMAIN f : (x # y) => (f[x] # f[y])}
ExistsGoodProphecy(Pred(_)) == \E q \in [Dom -> Pi] : Pred(q)
IsDomInj(DomInj)            == DomInj \in PartialInjections(Dom, DomPrime)
IsPredDom(PredDom, Pred(_)) == /\ PredDom \subseteq Dom
                               /\ \A q, r \in [Dom -> Pi] :
                                    (\A d \in PredDom : q[d] = r[d]) => (Pred(q) = Pred(r))
NewPSet(p, DomInj, PredDom) == { q \in [DomPrime -> Pi] :
                                   \A d \in (DOMAIN DomInj) \ PredDom : q[DomInj[d]] = p[d] }
ProphAction(A, p, pPrime, DomInj, PredDom, Pred(_)) ==
      A /\ Pred(p) /\ pPrime \in NewPSet(p, DomInj, PredDom)
ProphCondition(A, DomInj, PredDom, Pred(_)) ==
      A => ExistsGoodProphecy(Pred) /\ IsDomInj(DomInj) /\ IsPredDom(PredDom, Pred)
```
(Prophecy.tla lines 17-157; same as the paper pp.33-38.)
- Init^p = `Init /\ (p \in [Dom -> Pi])` (Fig. 13; when Dom is initially {} this is `p = << >>`, Fig. 10, 23)
- A^p = `ProphAction(A, p, p', DomInj_A, PredDom_A, Pred_A)`
- **Requirement** (4.5, pp.36-38, Fig. 14): `Spec => [][ /\_A \A<<k;K>> : ProphCondition(A, DomInj_A, PredDom_A, Pred_A) ]_vars`
- PredDom_A may be *larger* than necessary (p.37; Prophecy.tla:107-110) but not smaller: "Allowing a prediction to be used twice can rule out behaviors allowed by the original specification" (Prophecy.tla:105-107).
- Conclusion [PAPER, prose p.36]: "These definitions must satisfy certain conditions to ensure that \EE p : Spec^p is equivalent to Spec."

### 4.4 Soundness argument [MINE; the paper gives none]
Take sigma = s_0,s_1,... satisfying Spec. Fix e in Pi (**needs Pi # {}**). At every vars-changing step choose a true (A,k), and by ExistsGoodProphecy a witness f_i. For d in Dom_i define val(i,d) by following d forwards:
- vars-stuttering step: val(i,d) = val(i+1,d) (**needs Dom_{i+1} = Dom_i**);
- d in PredDom_A: val(i,d) = f_i[d];
- otherwise d in DOMAIN DomInj_A: val(i,d) = val(i+1, DomInj_A[d]) (needs DomInj_A[d] in Dom');
- otherwise, or if the chain never ends: val = e.

Set p_i = [d \in Dom_i |-> val(i,d)]. Then p_i in [Dom_i -> Pi]; p_i and f_i agree on PredDom_A so IsPredDom gives Pred_A(p_i); and p_{i+1} is in NewPSet. Hence Spec^p holds, with no compactness argument and **no finite-nondeterminism hypothesis** (unlike Abadi-Lamport 1991). Uses the axiom of choice at the meta level only.
- Injectivity of DomInj is never used: well-typedness (partial *function* Dom -> Dom') suffices for soundness. Harmless to keep.
- Pi must be constant (or at least non-shrinking).

### 4.5 Liveness and machine closure (4.6, pp.39-40)
Same recipe (L unchanged). But "If Spec has a liveness condition, the specification Spec^p ... can be weird": with Pi = Int \cup {infinity} in SendInt, choosing p' = infinity halts the system before the next Send; adding WF_vars(Next) then forbids that choice, so Spec^p is **not machine closed**. "This weirdness causes no problem. We don't have to implement SpecP. We use it only to check the correctness of Spec."
- [MINE] Consequence: a rule for \EE must not assume or conclude machine closure of Spec^p, and no step may replace `WF_vars(A)` by `WF_varsP(A^p)`: unlike for history variables, `ENABLED A` does not imply `ENABLED A^p`, so the two differ.
- [MINE] The condition may be proved from the full Spec *including* L (as the paper does p.61, where Spec contains Fairness): the construction only needs it on the behaviour at hand. It gives `S /\ L => \EE p : (S^p /\ L)`.

## 5. Stuttering variables (sect. 5)

### 5.1 Simple form (5.1, pp.40-41)
`top` is a value outside Sigma; initially s = top.
- (5.3) other actions: `A^s == (s = top) /\ A /\ (s' = s)`
- (5.4) after A: `IF s = top THEN A /\ (s' = initVal) ELSE /\ vars' = vars /\ s' = IF s = bot THEN top ELSE decr(s)`
- (5.5) before A: `ENABLED A /\ IF s = bot THEN A /\ (s' = top) ELSE /\ vars' = vars /\ s' = IF s = top THEN initVal ELSE decr(s)`
Sigma: "an arbitrary set having a well-founded partial order with smallest element bot", `decr(s) < s`.

### 5.2 Module `Stuttering` (VARIABLES s, vars; EXTENDS Naturals, TLC)
`top == [top |-> "top"]`; other values are records `[id, ctxt, val]`.
```
NoStutter(A) == (s = top) /\ A /\ (s' = s)
PostStutter(A, actionId, context, bot, initVal, decr(_)) ==
  IF s = top THEN A /\ s' = [id |-> actionId, ctxt |-> context, val |-> initVal]
             ELSE /\ s.id = actionId /\ UNCHANGED vars
                  /\ s' = IF s.val = bot THEN top ELSE [s EXCEPT !.val = decr(s.val)]
PreStutter(A, enabled, actionId, context, bot, initVal, decr(_)) ==
  IF s = top THEN enabled /\ UNCHANGED vars /\ s' = [id |-> actionId, ctxt |-> context, val |-> initVal]
             ELSE /\ s.id = actionId
                  /\ IF s.val = bot THEN s.ctxt = context /\ A /\ s' = top
                                    ELSE UNCHANGED vars /\ s' = [s EXCEPT !.val = decr(s.val)]
```
`ctxt` forces A to be executed in the context for which initVal was computed; `id` separates subactions sharing one s. Post/Pre add at least one step. `MayPostStutter`/`MayPreStutter` (Fig. 16) add one fewer, none if initVal = bot.
**Discrepancy**: in MayPreStutter the paper (p.44) sets `val |-> decr(initVal)`, the downloaded module (Stuttering.tla:129) sets `val |-> initVal`. [TLC] In the module version initVal of rank 1 yields 2 added steps and rank 3 yields 4 (rank 0 yields 0), so the "one fewer" comment is false there. Both versions are sound; only step counts differ. Any library must pick one (the paper's).

### 5.3 Conditions (5.3, p.46), for each use, "for some constant set Sigma"
1. "For every sigma in Sigma, the sequence sigma, decr(sigma), decr(decr(sigma)), ... is contained in Sigma and eventually reaches bot." Written:
```
StutterConstantCondition(Sigma, bot, decr(_)) ==
  LET InverseDecr(S) == {sig \in Sigma \ S : decr(sig) \in S}
      R[n \in Nat] == IF n = 0 THEN {bot} ELSE LET T == R[n-1] IN T \cup InverseDecr(T)
  IN  Sigma = UNION {R[n] : n \in Nat}
```
2. (5.6) `Spec => [][\A<<k;K>> : A => (initVal \in Sigma)]_vars`
3. (5.7) `Spec => [](\A<<k;K>> : enabled <=> ENABLED A)` [PreStutter only]

Conclusion: "\EE s : Spec^s is equivalent to the original specification". "The construction ensures that each behavior of Spec^s is obtained by adding stuttering steps to a behavior of Spec, so \EE s : Spec^s implies Spec" (unconditionally). Sigma, bot, decr are assumed independent of the context; initVal may depend on it (p.42).

[MINE]
- For soundness of `Spec => \EE s : Spec^s`, (5.7) can be weakened to `A => enabled` (one direction, on A steps). If `enabled` is too weak, Spec^s merely has extra halting behaviours, which Spec's safety part allows. The equivalence matters for machine closure, not for soundness.
- Condition 1 only needs: from initVal, iterating decr reaches bot in finitely many steps.
- Soundness argument: before/after each A(k) step insert the finite run of steps that change only s; needs the stuttering-closed \EE.
- L unchanged is fine: s not in L, L is stuttering-insensitive.

### 5.4 Infinite stuttering (5.4, p.47)
Needed when Spec1 may halt while internal variables of Spec2 change forever. With `UC == UNCHANGED vars`, `[Next]_vars` = `Next \/ UC`; add UC as a subaction, treat s as a *history* variable with UC^s implying `s' # s`, then `Spec^s == Init^s /\ [][Next^s]_<<vars,s>> /\ WF_<<vars,s>>(UC^s)`. "Since ENABLED UC^s equals TRUE, the fairness requirement implies that infinitely many UC^s steps occur."
- [MINE] The final equivalence (with the WF conjunct) does **not** follow from Theorem 1 plus the liveness recipe, because the added WF mentions s. It is a separate rule, justified by inserting infinitely many stuttering steps. PMS p.24 gives the compact version: conjoin `WF_s(s' # s)`.

### 5.5 Liveness (5.5, pp.47-48)
Same recipe. "If Spec is machine closed then Spec^s is also machine closed. However, putting it into a standard form with fairness conditions only on subactions of Next^s is not as simple as it is for history variables."

## 6. Composition, examples, completeness

- Variables are stacked: Spec_NL gets p then s in one module (6.5, p.60); the stuttering conditions are then stated for `SpecP`/`varsP` (Fig. 24), i.e. the rule is applied with the already augmented spec as base. Result `\EE s,p : Spec^ps` equivalent to Spec.
- Linearizable snapshot: `Spec_A` (Afek) implements `S_NL` via history h; `S_NL` implements `S_L` via prophecy p (Pi = Nat \ {0}, Dom = readers currently reading) and stuttering s (Sigma = SUBSET Readers, bot = {}, decr removes a chosen element). Advice p.57: put the prophecy variable on the high-level spec rather than on the algorithm.
- StutterConstantCondition(SUBSET Readers, {}, remove one) is true only if Readers is finite. The paper does not say so [MINE].
- **Completeness**: not in this paper. Only p.13: "it is *almost always* possible to construct the necessary refinement mapping by adding auxiliary variables". Lamport's publication page (saved `aux-specs/web/pubs.html`, entry "auxiliary") says he *hopes/believes* completeness holds "without the hypothesis of finite internal nondeterminism". PMS sect. 7 (pp.29-30) sketches completeness with history + stuttering + **prophecy constants**: `S1 => \E n \in P : T1(n)` with an *ordinary* quantifier over a constant, then a separate refinement mapping per n. Interesting for TLAPS: that route needs no prophecy rule for \EE.

## 7. What a prover needs

### 7.1 Classification of hypotheses
| Rule | Action/state/constant obligations (provable now, as ordinary obligations) | Temporal wrapper | Conditions to be checked syntactically |
|---|---|---|---|
| History | none | none | shape of Init^h, Next^h, vars^h; h fresh; exp_Init state level; no h' in exp_A |
| Subaction equiv. | (3.2) | `Safety => []Inv` | replacement inside a disjunctive representation |
| Prophecy | ProphCondition per subaction; `Pi # {}` [MINE] | `Spec => [][...]_vars` (invariant + PTL) | shape of Spec^p; p fresh; Pred/DomInj/PredDom without p; Pi constant; Dom a state function of vars [MINE] |
| Stuttering | StutterConstantCondition (constant; needs induction on Nat); initVal \in Sigma; `enabled <=> ENABLED A` | `[][..]_vars`, `[](..)` | shape of Spec^s; s fresh; Sigma,bot,decr constant; initVal without primes for PreStutter [MINE] |
| Infinite stuttering | `exp_UC # s` | WF conjunct | as history |

`Spec => [][P]_vars` is standard for TLAPS: prove Inv, prove `Inv /\ [Next]_vars => [P]_vars` at action level, close with PTL. ENABLED in (5.7) is the one awkward obligation; the weakening `A => enabled` avoids it.

### 7.2 Folding the disjunctive representation [MINE]
Any disjunctive representation is equivalent to `\E k : A(k)` with k ranging over tags/tuples (`<<"Undo", i>>`), the bounds K being conjuncts of A(k). Hence **one** schema covers all contexts, and the "is this a disjunctive representation" check becomes an ordinary action-level equivalence `Next <=> \E k : A(k)` proved by TLAPS. The same holds for the target: the user proves `NextP <=> \E k : ProphAction(A(k),...)`.

### 7.3 Rules as schemas [MINE; proposal, sound by the arguments of sect. 3-5 under the stated provisos]
All hypotheses are written as temporal formulas on purpose. An action formula placed bare in ASSUME speaks about the first step only (unless read as a validity), which would be unsound.

**H (functional history)**
```
ASSUME NEW STATE Init, NEW STATE vars, NEW ACTION A(_), NEW TEMPORAL L,
       NEW STATE f, NEW ACTION F(_,_)      \* F(k,h): h only as an argument
PROVE  (Init /\ [][\E k : A(k)]_vars /\ L)
         => \EE h : /\ Init /\ h = f
                    /\ [][\E k : A(k) /\ h' = F(k,h)]_<<vars,h>>  /\ L
```
**H-rel (relational, subsumes H, obligations only)**: for NI(_) state level, N(_,_) action level, J(_) state level:
```
  Init => \E u : NI(u) /\ J(u)
  Init /\ [][Next]_vars /\ L => [][\A u : J(u) /\ Next => \E w : N(u,w) /\ (J(w))']_vars     \* w rigid
  |-  Init /\ [][Next]_vars /\ L => \EE h : NI(h) /\ [][N(h,h')]_<<vars,h>> /\ L
```
Forward construction by dependent choice; steps with vars unchanged keep h, so J(h) must be preserved by them (take J a function of u and vars, or demand it). `(J(w))'` means J's state variables primed with w rigid. In practice drop J (J = TRUE) first; this is then clearly sound and gives H for free.

**Minimal axiom behind H**: `\EE h : h = f /\ [][vars' # vars /\ h' = F(h)]_<<vars,h>>` is valid for any f, F as above; conjoin with Spec, push Spec under \EE (h not free), and combine the two boxes at action level. The `vars' # vars` conjunct is needed: without it a step changing only h satisfies the first box but not `[Next /\ h'=F(h)]_<<vars,h>>`.

**P (prophecy)**
```
ASSUME NEW CONSTANT Pi, Pi # {}, NEW STATE Init, NEW STATE vars, NEW STATE Dom,
       NEW ACTION A(_), NEW ACTION DomInj(_), NEW ACTION PredDom(_), NEW ACTION Pred(_,_), NEW TEMPORAL L,
       S => [][vars' # vars]_Dom,        \* Dom changes only when vars does
       S => [][\A k : ProphCondition(A(k), DomInj(k), PredDom(k), LAMBDA q : Pred(k,q))]_vars
PROVE  S => \EE p : /\ Init /\ p \in [Dom -> Pi]
                    /\ [][\E k : ProphAction(A(k), p, p', DomInj(k), PredDom(k), LAMBDA q : Pred(k,q))]_<<vars,p>>
                    /\ L
       where S == Init /\ [][\E k : A(k)]_vars /\ L
```
**S (stuttering)**: same pattern with `NEW CONSTANT Sigma(_), bot(_), decr(_,_)`, `NEW STATE initVal(_)` for Pre (ACTION for Post), hypotheses StutterConstantCondition, `S => [][\A k : A(k) => initVal(k) \in Sigma(k)]_vars`, `S => [][\A k : A(k) => enabled(k)]_vars`.

### 7.4 What the tool must guarantee for these schemas to be sound
1. **Capture avoidance / freshness**: parameters are declared outside the \EE, so instantiating them with expressions mentioning the user's `h` must rename the bound h. That is exactly the "h not in Init, Next, vars, L" condition.
2. **No non-Leibniz use of operator arguments**: F(k,_) instantiated with `LAMBDA u : ... u' ...` or `ENABLED(... u ...)` breaks the rule (this is the "no h' in exp_A" condition). SANY attaches Leibniz information to operator parameters (tlapm: `src/sany/xml.ml:271 is_leibniz`; `src/expr/e_leibniz.mli`), but `src/frontend/action.ml:15,92-95,130` says tlapm lacks it at that point and *assumes* SANY prevents misuse. Whether this check happens when a theorem's NEW operator is instantiated is UNCERTAIN — must be tested before relying on a schema.
3. **Levels**: NEW CONSTANT / STATE / ACTION levels enforced at instantiation (Pi constant, initVal state level, f state level).
4. **\EE accepted under ASSUME/PROVE with temporal parameters**. The AST has `Tquant` (`src/expr/e_t.ml:77-78`). Whether SANY accepts `NEW ACTION F(_,_)` and tlapm instantiates second-order hypotheses by BY is UNCERTAIN (tooling tasks).
5. These schemas are not derivable inside TLAPS from first-order + PTL + \EE intro/elim (they build infinite sequences). They must be axioms (trusted library) or built-in rules. Alternative with a smaller trusted base: the minimal history axiom, one stuttering axiom, and prophecy constants (ordinary \E). UNCERTAIN how usable this is.
6. A user-level alternative is a syntactic tactic that recognises Theorem 1's shape. The schema route is preferable: it leaves shape-matching to ordinary equivalence proofs.

### 7.5 What the paper says about mechanical checking
| Item | Status in the paper |
|---|---|
| \EE formulas | not checkable by any tool (p.7) |
| Refinement theorems `Spec^a => M!Spec` | "We can write a TLA+ proof of this theorem and check it with the TLAPS theorem prover" (p.11) — possible, not done; all checked with TLC on finite models |
| Equality of two forms of NextH; `Next = Nxt` | TLAPS, one-line BY DEF (pp.16, 61) |
| (3.2) | "can be proved with TLAPS but cannot be checked with TLC" (p.18) |
| (4.9), (4.11), ProphCondition, (5.6), (5.7), StutterConstantCondition | "TLC can check" (pp.25, 29, 38, 46); no TLAPS proof |
| Theorems 1, 2, equivalence claims for p and s | no proof given |
| AfekSimplifiedH refinement | TLC, about 10 hours, 2 readers/2 writers/2 values, writes bounded to 3 (p.68) |

In the zip only `NewLinearSnapshotPS.tla` contains a proof (`BY DEF Next, Nxt, EndRd, IEndRd`). No THEOREM states anything with \EE; it appears only in comments.

## 8. Gaps in the printed side conditions [MINE] — relevant to soundness
Test specs: `/home/user/ee-work/aux-specs/side-condition-tests/G1..G5.tla` (TLC 1.8.0). In G1-G3 the paper's conditions hold on Spec (checked), Spec reaches x=1, and Spec^a cannot: so `Spec => \EE a : Spec^a` is false.

- **G1 `Pi # {}` missing** [TLC]. `x=0 /\ [][x=0 /\ x'=1]_x`, Pi = {}, Dom = IF x=1 THEN {1} ELSE {}, Pred = TRUE. ProphCondition holds (Dom = {} and [{}->{}] is nonempty), but NewPSet = [{1}->{}] = {}. Same defect in the one-prediction rule when the predicted action never occurs: (4.9) is vacuous and `p \in {}` is FALSE. (The paper only says "constant set".)
- **G2 `Dom` must not change when vars is unchanged** [TLC]. Dom depends on a variable w outside vars; w changes while vars and p stutter; p then has the wrong domain and `Pred(q) == DOMAIN q = Dom` blocks A, although ProphCondition holds. Paper: only "the appropriate state function Dom". Harmless if vars has all the variables.
- **G3 `initVal` must be prime-free for PreStutter** [TLC]. `A == x=0 /\ x'=1`, `initVal == IF x'=1 THEN 0 ELSE 1`, Sigma={0}: (5.6) holds because it is evaluated on the A step, but PreStutter evaluates initVal on a step with x'=x, giving 1, outside Sigma, from which decr never reaches bot; A never occurs. For PostStutter primes are legitimate (used in Fig. 24: `IF p'[i] = 1 THEN 1 ELSE 0`), which makes the mistake easy. `context` and `enabled` must be prime-free for the same reason.
- **G4 Theorem 2 with liveness** [TLC]. If "invariant of Spec" is read with Spec = S /\ L not machine closed, the theorem fails. A: x=0 /\ x' \in {1,2}; C: x=1 /\ x'=3; third disjunct FALSE replaced by B == x=2 /\ x'=3; L = <>(x=3); Inv == x # 2 is an invariant of S /\ L and gives (3.2), yet the new spec allows 0,2,3. Fix: Inv invariant of `Init /\ [][Next]_vars`.
- **G5 h' in exp_A**: see sect. 3. Not explicit in Theorem 1, only by omission from its list — and that list also omits the legitimate unprimed h.

Minor slips: p.38 `IsPredDom(PredDomUndo, ...)` should be `PredDomUndo(i)`; p.39 "SendSetUndoP (Figure 10)" in the discussion of SendSeq probably means SendSeqUndoP; fn 6 `bot < sigma for all sigma in Sigma` should exclude bot; p.19-20 `HSpec` = SpecH; Prophecy.tla:75-76 comment has the index shift reversed (DomInj itself is right).

These gaps do not affect the paper's examples. They matter because a proof assistant is used adversarially.

## 9. Modules obtained
From `https://lamport.azurewebsites.net/tla/auxiliary/auxiliary.html` (saved in `/home/user/ee-work/aux-specs/web/`) and `.../auxiliary/auxiliary.zip`, extracted to `/home/user/ee-work/aux-specs/auxiliary/` (identical .tla files also in `aux-specs/prophecy-simple/zip/`). All .tla files dated Oct-Dec 2016. With .pdf versions and Toolbox models. The seven top modules below marked * parse with SANY.

| Example | Modules |
|---|---|
| Rules | `Prophecy.tla`, `Stuttering.tla` |
| History | `MinMax1`, `MinMax2`, `MinMax2H`* |
| One prediction | `SendInt1`, `SendInt2`, `SendInt1P`* |
| Array | `SendSet`, `SendSetUndo`, `SendSetUndoP`* |
| Sequence | `SendSeq`, `SendSeqUndo`, `SendSeqUndoP`* |
| Stuttering | `Hour`*, `HourMin` |
| Snapshot | `Linearizability`, `LinearSnapshot`, `NewLinearSnapshot`, `NewLinearSnapshotPS`*, `AfekSimplified`, `AfekSimplifiedH`* |

There is no `History` module: Theorem 1 is applied by hand.
Suggested order for TLAPS experiments: MinMax2H, SendInt1P, SendSetUndoP, Hour, then SendSeqUndoP (recursive yBar) and the snapshot.
