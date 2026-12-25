# Design v2 — temporal quantifiers (`\EE`, `\AA`) in tlapm

Status: v2, after semantic review (review/R1-semantics.md) and usability review (review/R4-usability.md). v1 kept as DESIGN-v1.md.
Base: upstream main 342a744. Inputs: notes T1–T5, C1–C7 in `/home/user/ee-work/notes/`.

## 0. Principles

P1. **No grammar change.** Only constructs both parsers accept today: `\EE x : F`, `ASSUME NEW VARIABLE x, ... PROVE ...`,
    `SUFFICES ASSUME NEW VARIABLE ...`, pragma facts in `BY`.
P2. **Rules are checked, never trusted steps.** Each rule is a pragma (pseudo-method, like `ENABLEDrules`). Its OCaml checker
    inspects ONE obligation (full context incl. hidden hypotheses and definitions, visible facts, goal) and either rewrites the goal
    to TRUE or fails with an explanatory message. No backend is asked to believe anything about `\EE`.
P3. **Semantics**: sigma |= \EE x : F iff exist rho ~ sigma (stuttering-equivalent, all variables), tau =_x rho, tau |= F.
    `\AA x : F == ~\EE x : ~F`. This is a semantics only for formulas all of whose temporal quantifiers have an SI body (R1 Lemma A):
    such formulas are the only ones the rules accept (predicate WF below).
P4. **Sequents** are read pointwise at one behaviour; `Always` facts hold at all later suffixes. A fact
    `ASSUME NEW VARIABLE x, F PROVE G` at sigma means: for every same-length x-variant sigma' of sigma, F => G (no stuttering).
P5. Unknown => refuse. Every side condition is decided on the *fully unfolded* formula: before any check the checker expands ALL
    definitions reachable from the formulas it inspects (any visibility: user definitions, LET, step names, INSTANCE results),
    beta-normalises, and uses its OWN strict level function (below), never cached levels of `E_levels` (which are lax).

## 1. Syntactic predicates (on unfolded expressions)

### 1.1 Strict levels `slevel(e)` in {0,1,2,3} or FAIL (SANY's rules, Specifying Systems p.323)
- constants/rigid bound variables/`Fresh` of kind Constant: 0; `Flex` and variables bound by `\EE`/`\AA`: 1; `Fresh` State: 1,
  Action: 2, Temporal: 3; `Fresh` of kind Unknown, `Opaque` (except the whitelisted ENABLED wrapper produced by INSTANCE
  lambdification, level 1 if its argument passes the ENABLED rule), `At`, anything unrecognised: FAIL.
- `e'`: needs slevel(e) <= 1, result 2 (0 if slevel(e) = 0 may be kept as 2: conservative). UNCHANGED e: slevel(e) <= 1, result 2.
- `ENABLED A`: needs slevel(A) <= 2, result 1. `A \cdot B`: both <= 2, result 2.
- `[A]_v`, `<<A>>_v` (Sub): slevel(A) <= 2 and slevel(v) <= 1, result 2.
- `[][A]_v`, `<><<A>>_v` (Tsub), `WF_v(A)`, `SF_v(A)` (Fair): slevel(A) <= 2 and slevel(v) <= 1, result 3.
- `[]e`, `<>e`, `e ~> f`: arguments must not be of level 2 (0, 1 or 3), result 3. `-+->`: FAIL.
- `\EE`/`\AA`: body level /= 2, result 3. Rigid quantifiers, CHOOSE, set constructors: domains and body by max; CHOOSE/set constructs
  with a level-3 body: FAIL.
- other builtin constant operators, function application, records, tuples, IF, CASE, etc.: max of the arguments; a Boolean
  connective mixing a level-2 argument with a level-3 argument: FAIL.
- nested Sequent: max over hyps and goal (used only by SI below).

### 1.2 SI(e) — stuttering-insensitive
- slevel(e) = FAIL => NO.  slevel(e) <= 1 => YES.
- slevel(e) = 2 => NO.
- slevel(e) = 3: by structure: Boolean connectives, lists, IF (condition slevel <= 1), CASE: all parts SI; `[]`, `<>`, `~>`: parts SI;
  Tsub, Fair: YES (their strict level conditions hold); rigid `\A`/`\E`: domains slevel <= 1, body SI; `\EE`/`\AA`: body SI;
  nested Sequent: all declarations are `Fresh` of kind Constant (bounded domains slevel <= 1), all Facts and the goal SI — any `Flex`
  or non-constant `Fresh` declaration => NO; a `Fresh` of kind Temporal (identifier or application) => NO; anything else => NO.

### 1.3 WF(e) — every `\EE`/`\AA` occurring anywhere in the unfolded e has an SI body.

### 1.4 FV(e) — the set of context `Flex` hypotheses (by position) occurring in the unfolded e (occurrences reached through
definition bodies count). `ParamFree(e)`: the unfolded e mentions no `Fresh` of kind State/Action/Temporal/Unknown.

### 1.5 SafePos(i, e) — after unfolding: the variable/bound index i does not occur inside the argument of Prime, UNCHANGED, ENABLED,
`\cdot`, Sub/Tsub/Fair (action or subscript), any temporal operator, nor inside an argument of an application whose head is not a
builtin constant-level operator (an operator parameter of kind Constant as head is allowed; any other declared head: NO).

## 2. Provenance of facts ("derived" tag) and the proof-tree invariant

A hypothesis property `derived` is attached to `Fact` hyps at creation in exactly these places:
 (a) module level: theorem/axiom facts and module-level USE facts (`m_gen.ml`, `m_t.ml hyps_of_modunit`);
 (b) `p_gen.use_assertion`: the fact standing for a proved assertion, or for the SUFFICES sequent being justified;
 (c) `p_gen.gen_step Use`: the cited fact, unless it is an index to a step-name definition whose body is the alias
     `List (Refs, _)` of assumptions.
Never tagged: hypotheses of a theorem's sequent; hypotheses added by `prove_assertion` (ASSUME, SUFFICES ASSUME, HAVE, CASE, PICK,
TAKE); alias facts. The tag must not be propagated by `@@` onto rebuilt hypotheses of a different origin; a lost tag is conservative.

**INV** (R1): for every obligation `Gamma |- G` of a proof P, every `derived` Fact D of Gamma, every behaviour beta: if beta satisfies
all untagged Facts and Bounded domains preceding D, then beta satisfies D — provided the other obligations of P are valid. (Soundness
of the rules is a property of the whole proof tree, as for any SUFFICES step.)

**CleanCtx(ob)** := every untagged `Fact(e,_,_)` of the obligation context has WF(e) and SI(e); every Bounded domain has
slevel <= 1. (Hidden facts included.)
**WFCtx(ob)** := every untagged `Fact(e,_,_)` of the context has WF(e).

## 3. Rules

Common normal form (shared by all rules):
- `conj(e)`: flattened list of conjuncts (bulleted `/\` lists and infix `/\`, nested).
- Goal splitting: a goal `A => G0` is treated as goal G0 with the conjuncts of A as *goal antecedents*.
- A sequent fact S = `ASSUME NEW VARIABLE x1..xn, H1, .., Hk PROVE C` (only `Flex` declarations, then Facts; nothing else) is
  normalised to (xs; hyps = conj(H1) ++ .. ++ conj(Hk) ++ conj(A) if C is `A => C'`; concl = C' or C). Implication is split once.
- Comparison is `Expr.Eq` modulo binder names (after the WP-B fix) on expressions shifted to a common context; equalities are also
  compared modulo symmetry.
- *Available facts* := visible Facts of the obligation (each split into conjuncts) + goal antecedents.
- **Side hypotheses**: a hyp of S that does not mention any xi and equals an available fact.
- The rules match on the obligation as the user presented it (after `expand_defs` of the definitions cited in BY / USE); the side
  conditions (slevel, SI, WF, FV, SafePos) are decided on the fully unfolded formulas (P5).
`x` may be a list; order and length must agree with the quantifier's.

### R-EEI-var (pragma `EEIntro`) — variable witness
Goal `\EE x : F` (after goal splitting). The conjuncts of F[v/x] are all available facts, where each v is a context `Flex`
(found by first-order matching of F against the available facts, then VERIFIED by recomputing F[v/x]); the v pairwise distinct;
no v in FV(`\EE x : F`); ParamFree(F); WF(`\EE x : F`).

### R-EEI-eq (pragma `EEIntro`) — state-function witness, equational form
Goal `\EE x : F`. A visible `derived` sequent fact S normalised to (xs; hyps; concl) with concl == F, and every hyp is either
`[](xi = ti)` (exactly one per xi; slevel(ti) <= 1; no xj occurs in any tk) or a side hypothesis. WF(goal); WFCtx.
(tau := sigma with xi := ti pointwise; tau =_x sigma; context assumptions and side hypotheses are x-free hence hold at tau.)

### R-EEE (pragma `EEElim`) — elimination
Goal G (after splitting; goal antecedents A). An available fact E = `\EE x : F` (or `B => \EE x : F` with conj(B) available).
A visible `derived` sequent fact S normalised to (xs; hyps; concl) with concl == G (x-free: no reference to the sequent's Flex),
hyps = conj(F) (as sets, modulo Eq) plus side hypotheses. Conditions: CleanCtx(ob); SI and WF of G and of every goal antecedent;
WF(E).
(sigma |= E gives rho ~ sigma, tau =_x rho, tau |= F; untagged facts and antecedents are SI and x-free so hold at tau; derived
facts hold at tau by INV; hence all hyps of S hold at tau, so tau |= G, so sigma |= G.)

### R-AAI (pragma `AAIntro`) — generalisation
Goal `\AA x : F`. Visible `derived` S normalised to (xs; hyps; concl), concl == F, all hyps side hypotheses. CleanCtx; SI and WF of
goal antecedents; WF(goal).

### R-AAE (pragma `AAElim`) — instantiation by variables
Goal G. Available fact `\AA x : F` with G == F[v/x], v as in R-EEI-var (distinct context Flex, not in FV of the quantified formula,
ParamFree, WF).

### R-HIST (pragma `EEHistory`)
Goal (conjunct set) `\EE h : (h = f) /\ [][v' # v /\ h' = g]_<<h, v>>` (subscript `<<h,v>>` or `<<v,h>>`; `v' # v` or `v # v'`).
h not in f, v (syntactic, h is bound); slevel(f) <= 1; slevel(v) <= 1; slevel(g) <= 2; SafePos(h, g).

### R-CLOCK (pragma `EEClock`)
Goal exactly `\EE t : (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t` (conjunct set).

### R-PROPH (pragma `EEProphecy`) — guarded one-step prophecy
Goal exactly
`(Pi # {}) /\ [][C => \E i \in Pi : P]_v  =>  \EE p : (p \in Pi) /\ [][v' # v /\ IF C THEN P[p/i] /\ p' \in Pi ELSE p' = p]_<<p, v>>`
slevel(Pi) = 0; slevel(v) <= 1; slevel(C) <= 2, slevel(P) <= 2; p not in Pi, v, C, P(i); SafePos(i, P); the instance P[p/i] is
recomputed by the checker and compared. (p_j := CHOOSE i \in Pi : P at the first step k >= j that changes v and satisfies C.)

### Stretch (after experiments): R-TICK `\EE t : (t = FALSE) /\ [][t' = ~t /\ v' = v]_t /\ []<><<TRUE>>_t`; R-STUT (R1 section 5).

## 4. Backends (work packages A and B, in progress)
B1 atom identity (capture-free keys; #310/#376) **together with instantiation of cited sequent facts**: a visible sequent fact in
negative position `ASSUME NEW c.., NEW VARIABLE h.., Hs PROVE C` is instantiated, for PTL, by the context hypotheses of the same
name and kind (Constant->Constant with bounded domain turned into a premise; Flex->Flex only if the target is not in FV of the
sequent and targets are pairwise distinct); without a match the fact becomes an opaque atom / is dropped. (R4 F1: all experiments
and many user proofs rely on "BY Lemma, PTL".)
B2 `\EE`/`\AA` as opaque atoms in first-order backends. B3 PTL key. B4 nested sequents with declarations in positive position
(PTL) and `NEW VARIABLE` sequents in first-order backends — **soundness precondition of R-EEE/R-AAI** (R1 F3).
B5 ENABLED expansion keyed on binders. B6 small fixes incl. #385 (blocks `Inner(q) == INSTANCE`). B7 fingerprints.

## 5. Idioms
```
\* elimination (implication form keeps the scope Always)
<1>2. \EE h : H(h)
<1>3. ASSUME NEW VARIABLE h PROVE H(h) => G          <ordinary proof>
<1>4. G                                              BY <1>2, <1>3, EEElim
\* or: <1>3. SUFFICES ASSUME NEW VARIABLE h, H(h) PROVE G   BY <1>2, EEElim

\* introduction with a state function hbar (use (h = hbar)' with PTL, not h' = hbar')
<1>1. ASSUME NEW VARIABLE h PROVE Spec /\ [](h = hbar) => HSpec(h)
<1>2. Spec => \EE h : HSpec(h)                       BY <1>1, EEIntro

\* history variable
<1>1. \EE h : (h = f) /\ [][v' # v /\ h' = g]_<<h, v>>   BY EEHistory
```
SANY forbids re-using a declared name as bound variable: eigenvariables need names distinct from the `\EE`-bound ones in scope.

## 6. Tests
Positive tests per rule and per accepted shape. Soundness tests (one false theorem per file): T1 §8, C2 §7, R1 attacks
(FreeDef, FreeDef2, TsubLax, SeqAssm, NonSIBody), action-level context / goal / goal antecedent, assumption-sequent laundering,
TEMPORAL/ACTION parameters, h' hidden in g (UNCHANGED, definition, operator argument, ENABLED, EXCEPT, CHOOSE), witness term
mentioning x or of level 2, non-injective variable witnesses, prophecy with non-constant Pi or i under prime, side hypothesis
mentioning x, etc.
