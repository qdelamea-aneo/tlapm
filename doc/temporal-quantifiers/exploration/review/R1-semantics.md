# R1 — Semantic soundness review of DESIGN.md v1 (`\EE` / `\AA` in tlapm)

Reviewer lens: semantic soundness proofs of the rules of section 3 against P3/P4.
Scratch files (all run with the unmodified `tlapm-dev`): `/home/user/ee-work/review/R1-semantics/`.
Tags: **[PROVED]** = hand proof below; **[RUN]** = executed with tlapm-dev; **[READ]** = from the source.

## 0. Verdict

The rule set is sound in its core: with the corrections below I could prove every rule of section 3
(R-EEI-var, R-EEI-eq, R-EEE, R-AAI, R-AAE, R-HIST, R-CLOCK, R-PROPH) against P3/P4, and R-HIST,
R-CLOCK and R-PROPH are valid literally as stated. The design is **not sound as written**, for
reasons that all sit in the two syntactic predicates and in one unstated side condition, not in the
shape of the rules:

1. the freshness condition "v not free in `\EE x : F`" of R-EEI-var / R-AAE is unsound if tested on
   folded terms (complete `FALSE` derivation with R-AAI + R-AAE and today's backends) and it ignores
   non-constant parameters;
2. SI's clauses "level <= 1 => yes" and "Tsub/Fair => yes" trust `E_levels`, which is lax
   (`Sub` is 2 and `Tsub`/`Fair` are 3 whatever is inside): a false theorem is accepted by R-EEE;
3. SI's clause for nested sequents is false for sequents that declare `NEW VARIABLE` (or any
   non-constant parameter); only backend fix B4 stands between it and a false theorem;
4. P3 is not a well-defined semantics for a `\EE` whose body is not SI (alpha-conversion fails), and
   both parsers accept such bodies; R-EEI-var, R-EEI-eq, R-AAE have no guard.

All four have cheap, purely syntactic fixes. The provenance mechanism (section 2) gives the right
answers, but its justification is wrong for the main idiom (`SUFFICES ... BY EEElim`) and has to be
restated as an invariant over the proof tree (finding 5).

## 1. Semantic framework used

Behaviours are infinite state sequences; a state assigns a value to every variable name.
`rho ~ sigma`: stuttering equivalent (same sequence after removing repetitions; hence same first
state). `tau =_x rho`: same length, pointwise equal except on x.
P3: `sigma |= \EE x : F` iff there are `rho ~ sigma`, `tau =_x rho`, `tau |= F`.

**Def (semantic SI).** e is SI iff its value is the same on sigma and on every `rho ~ sigma`.
**Def (L1 for e and z).** e has the same value on sigma and on every `tau =_z sigma`.

- **Lemma A [PROVED].** L1 holds for every expression e and every variable z not free in e (after
  unfolding all definitions), *provided every `\EE`/`\AA` occurring in e has a semantically SI body*.
  Induction on e; the only non-trivial case is Tquant. Given `sigma' =_z sigma`, `rho ~ sigma`,
  `tau =_x rho`, `tau |= F` with F SI: stretch to `rho^` obtained from sigma by *only adding*
  stuttering steps and `tau^ ~ tau`, `tau^ =_x rho^` (block-wise stretching; `tau^ |= F` by SI of F).
  Add the same steps to sigma', get `rho'^ =_z rho^`; put `tau'^ := tau^` with z taken from `rho'^`.
  Then `tau'^ =_x rho'^`, `tau'^ =_z tau^`, so `tau'^ |= F` by the induction hypothesis.
- **Lemma A fails without the proviso [PROVED].** `F == \EE q : (y' # y)`; sigma with (y,z) =
  (0,0),(0,0),(1,0),...: true (drop the first step). `sigma' =_z sigma` with z changing in step 0:
  false. Worse, alpha-conversion fails: with `A == ~\EE q : (y' # y)`,
  `\EE x : [](x = 0) /\ A` and `\EE u : [](u = 0) /\ A` differ on a behaviour whose first step
  changes only the variable named x and whose second step changes y. The erratum semantics
  (`nat` after erasing x) has the same defect. So P3 is a semantics only for formulas all of
  whose Tquant bodies are SI.
- **Lemma B [PROVED].** Under that proviso the design's SI clauses are semantically SI and satisfy
  L1, *except* the clauses named in findings 2 and 3. Checked clause by clause: level <= 1 with a
  genuine state-level expression (first state only; ENABLED A quantifies over whole next states
  but depends only on the free variables of A); Boolean connectives, IF, CASE (value determined by
  the values of the parts; the CHOOSE in CASE depends only on those); `[]`, `<>`, `~>` of SI parts;
  `[][A]_v`, `<><<A>>_v`, WF, SF **when level(A) <= 2 and level(v) <= 1**; rigid quantifiers
  (domain value fixed by the first state; body SI for every value); Tquant with SI body (SI by
  definition of P3, L1 by Lemma A); unfolding (TLA+ operator application *is* naive substitution);
  a Fact with time `Always` means `[]e`, SI when e is.
- **Lemma C (renaming) [PROVED].** If v, x are variables, v not free in F (definitions unfolded) and
  Lemma A's proviso holds for F: `sigma |= F[v/x]` iff `sigma[x := sigma(v)] |= F`. (Semantics is
  invariant under the transposition of the names x and v; then L1 for v.) ENABLED is covered
  because the renaming is injective on the free variables of F.

**Meaning of a `NEW VARIABLE` sequent fact.** `ASSUME NEW VARIABLE x, F PROVE G` as a fact at
sigma can only mean: for all `sigma' =_x sigma` (same length, **no stuttering**),
`sigma' |= F` implies `sigma' |= G`. That is what a proof of the sequent in a context Gamma0
establishes (flat obligation valid on all behaviours + Lemma A for the assumptions of Gamma0), and
it is all it establishes when Gamma0 contains non-SI assumptions (C2 6.3). It is *not* `\AA x : F => G`.

**Invariant INV (what "derived" must mean).** For every obligation `Gamma |- G` generated from a
proof P, every Fact D of Gamma tagged `derived`, every behaviour beta and every interpretation of
the declared parameters: if beta satisfies all untagged Facts and Bounded domains that precede D
(Always facts boxed), then beta satisfies D (boxed if Always) — *provided all obligations of P
outside the justification subtree in which D is the SUFFICES fact are valid*. See finding 5.

## 2. Findings

### F1 — BLOCKER — R-EEI-var / R-AAE: "v not free in the quantified formula" must look through definitions and parameters
*Item*: section 3, R-EEI-var ("no v free in `\EE x : F`"), R-AAE ("v as in R-EEI-var"); section 3
preamble ("All comparisons are Expr.Eq ... after shifting to a common context").
*Problem (a)*: in tlapm a hidden definition is an `Ix` to a `Defn` hypothesis; an index-based
occurrence check on the folded term does not see a module VARIABLE used inside the definition body.
Sections 1.1 and 1.2 say "definitions looked through"; the freshness condition does not.
*Counterexample [RUN, `FreeDef2.tla`, "All 4 obligations proved" today]*:
```
VARIABLES v, w
Foo(a) == ENABLED (a' # v')
THEOREM G == ASSUME NEW VARIABLE x PROVE Foo(x)   BY ExpandENABLED DEF Foo   \* valid
THEOREM N == ~Foo(v)                              BY ExpandENABLED DEF Foo   \* valid: ENABLED (v' # v')
```
R-AAI on G (module-level theorem, clean context) gives `\AA x : Foo(x)` (true). R-AAE with witness
v and goal `Foo(v)` matches `F[v/x]`, and v does not occur in the folded `\AA x : Foo(x)`: accepted.
With N: `FALSE`. Mirror image for R-EEI-var in `FreeDef.tla` [RUN, 4 obligations proved]:
`Foo(a) == ~ENABLED (a' # v')`, `Foo(v)` is provable, `\EE x : Foo(x)` is false, and
`ASSUME NEW VARIABLE x PROVE ~Foo(x)` is provable.
*Problem (b)*: a parameter of kind STATE/ACTION/TEMPORAL (or a non-constant operator parameter)
occurring in F may be instantiated by an expression that mentions v when it is declared *after* v
(typical: module `VARIABLE v`, theorem `ASSUME NEW ACTION A`). The schema
`ASSUME NEW ACTION A PROVE ~ENABLED (v' # w' /\ A) => \EE x : ~ENABLED (x' # w' /\ A)` passes
R-EEI-var, and its instance `A <- (v' = w')` is `TRUE => FALSE`. I found no backend that performs
this instantiation (B2 keeps such atoms rigid), so (b) alone is a latent hole.
*Fix*: define `FV(e)` = set of context `Flex` positions reachable from e through **every** `Defn`
body (any visibility, LET, INSTANCE-expanded, step-name definitions, Ix to Facts), transitively.
Require `v \notin FV(\EE x : F)`. Refuse if F (unfolded) mentions a `Fresh` of kind /= Constant
declared after some witness v, or any Opaque/unknown head. The bound-variable conditions of the
other rules ("x not free in t / G' / f / v") are safe syntactically because a context definition
cannot mention a variable bound inside the fact or goal.

### F2 — BLOCKER — SI trusts `E_levels`; Tsub/Fair/Sub/ENABLED need strict level guards
*Item*: 1.1, clauses "level(e) <= 1 => yes" and "`[][A]_v`, `<><<A>>_v`, WF, SF: yes".
*Problem [READ `e_levels.ml:877-901`, `:423-431`, `:1008`]*: `Sub` gets level 2 and `Tsub`/`Fair`
level 3 whatever the levels of A and v; `Opaque` is level 0; `Fresh ... Unknown` is level 0. The
default parser accepts `[][ [](y' # y) ]_z` and `ENABLED [ [](y' # y) ]_z` [RUN: both parse and
are "proved" as `P |- P`; the second has computed level 1]. `[][A]_v` is SI only for A of level <= 2.
*Counterexample [RUN, `TsubLax.tla`, "All 3 obligations proved"]*:
```
St == y' = y        H == [][ []~St ]_z
E(x) == [][~(x' = x) => St]_x /\ []<><<~(x' = x)>>_x
THEOREM Bad == ASSUME H, <><<TRUE>>_z, \EE x : E(x) PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, E(x) PROVE FALSE   BY <1>1, PTL DEF H, E     \* proved today, and valid
<1> QED  BY <1>1, EEElim     \* CleanCtx: H, <><<TRUE>>_z are Tsub => SI; \EE body SI; SI(FALSE)
```
`Bad` is false: z changes in step 0, y changes in every step; `\EE x : E(x)` is valid (insert one
stuttering step after each step and toggle x there). H is not SI: it fails after inserting a step.
The formula H is rejected by SANY, but tlapm does not run SANY by default and P5 says "unknown =>
refuse".
*Fix*: SI must first run its own **strict level check** (SANY's rules, SS p.323) on the unfolded
expression and answer NO when it fails: Prime argument <= 1; ENABLED argument <= 2 and, inside it,
no temporal operator at all; `Sub`/`Tsub`/`Fair`: level(A) <= 2 and level(v) <= 1 by that same
strict check; `[]`/`<>`/`~>` arguments not of level 2; no Opaque; no parameter of kind Unknown
outside a beta-redex. Reject Opaque before the level test (today the first clause says YES for an
Opaque atom, contradicting the last clause). Use the same strict check for `level(t)`, `level(f)`,
`level(v)`, `level(g)`, `level(P)`, `level(Pi)` in R-EEI-eq, R-HIST, R-PROPH.

### F3 — MAJOR — SI clause for nested sequents is false when the sequent declares anything but constants
*Item*: 1.1 "nested Sequent: every Fact and Bounded domain SI, goal SI"; CleanCtx; DerivedSeq.
*Problem*: an assumption `ASSUME NEW VARIABLE x, F PROVE G` quantifies over the same-length
x-variants of the current behaviour (section 1 above). That is not invariant under stuttering even
when F and G are SI. With `NEW STATE/ACTION/TEMPORAL` the quantification ranges over state
functions that can depend on the variable being eliminated, so L1 fails as well.
*Counterexample [RUN, `SeqAssm.tla`: all obligations proved today except the R-EEE step]*:
```
B(x) == (x = 0) /\ [][ x' = 1 /\ (x = 0 => y' = y) ]_<<x,y>>
THEOREM T == ASSUME ASSUME NEW VARIABLE x, B(x) PROVE FALSE,  \EE x : B(x)  PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, B(x) PROVE FALSE   BY <1>1, PTL    \* re-derives the assumption: now a proved step
<1> QED BY <1>1, EEElim          \* DerivedSeq(<1>1) holds; CleanCtx holds by the sequent clause
THEOREM Bad == ASSUME y' # y, \EE x : B(x) PROVE FALSE          \* false; \EE x : B(x) is valid (T1 4.5)
<1>1. ASSUME NEW VARIABLE x, B(x) PROVE FALSE   <proved today with PTL + Zenon>
<1> QED BY <1>1, T, PTL                                         \* proved today by LS4 (hole C2 5.1)
```
T is invalid under P4: on a behaviour whose first step changes y, no same-length x-variant
satisfies B. Two consequences. (i) DerivedSeq and the alias exclusion do **not** keep assumption
sequents out: one PTL step launders them. The real protection must be CleanCtx. (ii) The last
step is exactly what B4 (PTL) removes; Zenon, SMT and Isabelle fail on it today [RUN]. So with B4
implemented as written I have no end-to-end exploit, but soundness of R-EEE then rests on a
backend never matching a positive nested Flex-sequent against a proved step.
*Fix*: in SI, a nested Sequent is SI only if every declaration in it is `Fresh` of kind Constant
(any arity; Bounded domains of level <= 1) and all its Facts and its goal are SI. Any `Flex`, any
`Fresh` of kind State/Action/Temporal/Unknown: NO. Nothing is lost: such theorems cannot be
discharged soundly anyway. State in the design that B4 is a soundness precondition of R-EEE, not
only a bug fix, and add `SeqAssm.tla` as a soundness test. With this fix DerivedSeq is implied by
CleanCtx for R-EEE/R-AAI; keep it as defence in depth.

### F4 — MAJOR — `\EE` with a non-SI body: P3 is ill-defined, R-EEI-var / R-EEI-eq / R-AAE have no guard
*Item*: P3; R-EEI-var ("Sound in any context"), R-EEI-eq ("No SI condition"), R-AAE.
*Problem*: Lemma A and Lemma C need every Tquant body to be SI. C5 (a03) reports that both
parsers accept an action-level body; tlapm proofs go through with such formulas as opaque atoms
[RUN, `NonSIBody.tla`, 6 obligations proved]. With `A == ~\EE q : (y' # y)`:
R-EEI-var derives `[](v = 0) /\ A |- \EE x : [](x = 0) /\ A`, false on a behaviour whose first step
changes only x and whose second changes y; R-EEI-eq derives the same from
`ASSUME NEW VARIABLE x, [](x = 0) PROVE [](x = 0) /\ A` proved under assumption A. The meaning of
*every* `NEW VARIABLE` sequent proved under such an assumption is affected (INV needs Lemma A).
I could not turn this into `FALSE` inside the calculus (the provers see A as an atom), and the
"false" statements are false only because P3 breaks alpha-conversion there.
*Fix*: declare such formulas ill-formed. Predicate `WF(e)`: every Tquant in e (unfolded) has an SI
body. Require WF of the principal formula in R-EEI-var/R-AAE/R-EEI-eq, and WF of every untagged
Fact of the context in every rule that uses a `NEW VARIABLE` sequent (R-EEI-eq, R-EEE, R-AAI).
Better: one elaboration-time error for any `\EE`/`\AA` body that is not SI.

### F5 — MINOR (proof repair, no rule change) — "derived" in the SUFFICES justification
*Item*: section 2 ("derived facts ... transfer for free"), tag place (b), soundness text of R-EEE.
*Problem*: in `<1>3. SUFFICES ASSUME NEW VARIABLE h, H(h) PROVE G  BY <1>2, EEElim` the obligation
is `Gamma, S, E |- G` where S is a *hypothesis* [READ `p_gen.ml:186-211, 350-359`: `use_assertion
~suffices:true`, Visible]. "S was proved for all behaviours" is false there, and the obligation
accepted by the checker is not valid pointwise (S holds at sigma, the argument needs it at tau).
*Repair*: soundness is a property of the proof tree. The siblings after the SUFFICES step prove
`Gamma, h, H |- G` on all behaviours; with Lemma A this gives S at every behaviour satisfying the
assumptions of Gamma, in particular at tau. This is INV of section 1; it holds for the three tag
places by induction on the proof (module facts are valid; a proved assertion follows from the
assumptions of its context; an `Ob_support` obligation proves the cited expression from the same
context; a cited copy of an assumption trivially follows from it). Consequences to write down:
(i) the R-EEE/R-AAI/R-EEI-eq obligation of a SUFFICES step is only meaningful together with the
rest of the proof — as for any SUFFICES, but here the obligation is not valid in isolation, so it
must never be exported or cached as a standalone fact; (ii) the alias exclusion in (c) is by body
shape `List (Refs, _)` and so also covers the names of SUFFICES/HAVE/PICK steps cited by later
siblings [READ `prove_assertion`], good; (iii) the tag must not travel through `@@` (which copies
all properties of its right operand) onto a rebuilt hypothesis.

### F6 — MINOR — R-CLOCK is valid but is a clock, not a stuttering variable
The witness toggles t on every step of sigma; no step is inserted and ticks coincide with real
steps. If T5 needs ticks that leave the other variables unchanged (AUX 5.4), the rule is
`\EE t : (t = FALSE) /\ [][t' = ~t /\ v' = v]_t /\ []<><<TRUE>>_t` (section 5 below, TICK), which
needs insertion and is not derivable from R-CLOCK + R-HIST.

### F7 — MINOR — conservative restrictions that are not needed for soundness (keep or relax knowingly)
- R-HIST: `v' # v` is not needed for existence (it makes h deterministic); h under ENABLED in g is
  harmless (h' is bound there, unprimed h is the current value); R-EEI-eq does not need DerivedSeq
  (the pointwise reading of S at sigma is enough); R-AAI needs no condition on F.
- SafePos: the text does not say whether a declared *constant* operator parameter head is allowed;
  it is safe (rigid, Leibniz by G2 5.2). Say so explicitly.
- R-PROPH predicts only the next v-changing step, not "the next A step" as in AUX/PMS
  (no `p' = p` branch). Sound, weaker than the papers' rule.

## 3. Rule-by-rule proofs (with the corrected side conditions)

Throughout: sigma satisfies the untagged Facts of Gamma (Always ones boxed); INV gives the tagged ones.

**R-EEI-var [PROVED, needs F1, F4].** Visible fact `F[v/x]` at sigma. Put rho := sigma,
`tau := sigma[x := sigma(v)]` (list case: simultaneously; pairwise distinctness of the v makes the
renaming injective). By Lemma C, `tau |= F`. Any context, any time. v may occur in assumptions and
under ENABLED in the fact. Unsound without injectivity (`ENABLED (x1' # x2')`) or with v free in F
through a definition (F1).

**R-AAE [PROVED, needs F1, F4].** `sigma |= \AA x : F` means F holds on every `tau =_x rho`,
`rho ~ sigma`. Take rho := sigma, `tau := sigma[x := sigma(v)]`; Lemma C gives `sigma |= F[v/x]`.

**R-EEI-eq [PROVED, needs F4 for the assumptions].** `tau := sigma[x_i := t_i(sigma_n)]` pointwise.
level(t_i) <= 1 (strict) and no x_j in any t_k give `tau |= [](x_i = t_i)`. S at sigma (INV; in the
SUFFICES form, validity of `Gamma, x, [](x = t) |- F` plus Lemma A for Gamma's assumptions) applied
to the x-variant tau gives `tau |= F`; rho := sigma. No SI, no CleanCtx: correct. Several variables,
one fact each or one conjunction: same proof. A triangular system (t_2 mentioning x_1) would also
be sound; the design refuses it, fine. No substitution is performed, so no ENABLED capture.

**R-EEE [PROVED, needs F2, F3, F4].** From E at sigma: `rho ~ sigma`, `tau =_x rho`, `tau |= F`
(x renamed apart; no SI(F) needed under P3). Every untagged Fact and Bounded domain is SI and
x-free: holds at rho (SI) and at tau (L1). INV at tau gives S at tau: all x-variants of tau, in
particular tau itself, satisfy `F => G`; so `tau |= G`; G is x-free and SI: `sigma |= G`.
CleanCtx on the obligation of *use* is the right place: assumptions never leave a context, so it
covers the context where S was proved. SI(G) and CleanCtx are both necessary (C2 `E1.tla`).

**R-AAI [PROVED, same needs].** For arbitrary `rho ~ sigma`, `tau =_x rho`: assumptions hold at
tau as above; S at tau gives `tau |= F`. Hence `sigma |= \AA x : F`.

**R-HIST [PROVED, valid as stated].** rho := sigma; `h_0 := f(s_0)`;
`h_{n+1} := g` evaluated on `<<s_n[h := h_n], s_{n+1}>>` if `v(s_{n+1}) # v(s_n)`, else `h_n`.
SafePos(h, g) with level(g) <= 2 makes that value independent of `h_{n+1}` (no h under prime,
UNCHANGED, subscript, `\cdot`, non-constant operator argument). h not in f, v. v-changing steps
satisfy the action, the others leave `<<h, v>>` unchanged. Unprimed h in g: fine. ENABLED and
primes of other variables in g: fine. v need not contain the variables of g. The construction even
tolerates the lax `Sub` level (g may depend on the whole suffix, never on later h), but apply the
strict check anyway.

**R-CLOCK [PROVED, valid as stated].** rho := sigma, `t_n := (n odd)`. Every step satisfies
`t' = ~t` and changes t, so both `[][t' = ~t]_t` and `[]<><<t' = ~t>>_t` hold.

**R-PROPH [PROVED, valid as stated].** rho := sigma. For n let k(n) be the least `k >= n` whose
step changes v, if any. `p_n := CHOOSE i \in Pi : P(i)` holds on step k(n) (exists by the
hypothesis); a fixed element of Pi if there is no such k (`Pi # {}`). If step n leaves v unchanged,
k(n) = k(n+1), so `p_{n+1} = p_n`: stuttering on `<<p, v>>`. If it changes v, k(n) = n: `v' # v`,
`P[p/i]` (SafePos(i, P): every occurrence of p is evaluated in the current state, where it is
`p_n`), `p_{n+1} \in Pi`. `Pi # {}` is enough. Pi must be constant *in this form*: with
`Pi == {y}`, `v == y`, `P == (i = y)` the hypothesis is valid and the conclusion fails once y
changes twice. v need not contain the variables of P. Sound generalisation, if wanted: Pi of level
<= 1 with every variable of Pi occurring in v, and `p' \in Pi'` in the conclusion.

## 4. Answers to the scrutiny list

1. **SI.** ENABLED: fine for genuine state level (F2 for the lax cases). Rigid quantifiers with
   state-level domains: fine. IF/CASE: fine. Always facts: fine. `[]e`, e state predicate: fine.
   Tsub/Fair with arbitrary action or subscript: **not** SI (F2). Tquant with SI body: SI and L1
   hold, and P3 = erratum semantics there; the body condition is necessary (Lemma A). Nested
   sequents: clause wrong for non-constant declarations (F3); a sequent of computed level <= 1
   (`NEW VARIABLE x`, state-level F, G) is caught by the first clause and that case is harmless
   (first state only). Parameters: `NEW STATE s`, `ENABLED A` for `NEW ACTION A` are fine in the
   outer context under G2's substitution-instance reading, because the eliminated variable is bound
   later and instances cannot capture it; not fine inside an assumption sequent (F3) nor in
   R-EEI-var/R-AAE when declared after v (F1b).
2. **Provenance.** Tags (a), (b), (c) satisfy INV, including Ob_support facts and facts proved in a
   Now scope (they carry the enclosing flag; INV is stated with times). CleanCtx is the right
   condition once SI is corrected. DerivedSeq does not exclude laundered assumption sequents (F3).
   SUFFICES: sound, but by a proof-tree argument (F5).
3. **Time.** R-EEE, R-AAI and the others are pointwise implications at one behaviour, so no
   combination of Now/Always breaks them: E Always or Now (only E now is used); S Always or Now
   (only S at tau is used); F inside S gets `compute_time`, Always only if box-closed, which is
   right because `tau |= F` then gives `tau |= []F`. In an Always scope all assumptions are boxed,
   the obligation is valid at every suffix, so G (or `\AA x : F`) may be recorded Always. After
   `SUFFICES ASSUME NEW VARIABLE x, F`, `check_time_change` turns the scope to Now when F is Now
   [READ]. B6 "box_closure through Tquant with box-closed body" is sound in both polarities
   [PROVED: suffix property of `~`, and re-attaching the prefix for the converse direction].
4. **Several variables, ENABLED.** See R-EEI-eq, R-EEI-var above and F1.
5. **R-HIST.** See proof; all listed variations are harmless.
6. **R-PROPH.** Valid literally; conditions are sufficient; SafePos is slightly stronger than needed.
7. **R-CLOCK.** Valid literally (F6 on what it does not give).

## 5. Primitive rules needed for finite stuttering variables

R-EEI-*, R-HIST, R-PROPH, R-CLOCK all take rho = sigma; none can lengthen a behaviour, so
`x \in {0,1} /\ [][x' = 1 - x]_x => \EE m : <two m-steps between x-steps>` is out of reach. One
insertion primitive is needed (elimination already handles stuttering through R-EEE).

**R-STUT (candidate), post-stuttering with a count chosen at the step.** Goal exactly
```
[][K \in Nat]_v  =>
  \EE s : /\ s = 0
          /\ [][ \/ s = 0 /\ v' # v /\ s' = K
                 \/ s \in Nat \ {0} /\ v' = v /\ s' = s - 1 ]_<<s, v>>
          /\ []<>(s = 0)
```
Conditions (strict levels): level(v) <= 1; level(K) <= 2; s not free in v, K (syntactic, s is
bound); no temporal operator inside K. The premise is necessary: K = -1 would block every later
change of v.
*Soundness sketch.* Let `K_n` be the value of K on step n of sigma when that step changes v
(a natural number by the premise). rho := sigma with `K_n` copies of `s_{n+1}` inserted after each
such step; every block is finite, so rho is infinite and `rho ~ sigma`. tau: after a v-changing
step n the state `s_{n+1}` occurs `K_n + 1` times in rho and s takes the values
`K_n, K_n - 1, ..., 0` on these occurrences; s = 0 everywhere else. A v-changing step starts from
s = 0 and sets `s' = K` (K does not mention s, and its two states are those of sigma up to s).
Inserted steps are full stuttering steps of rho, so `v' = v`, with `s' = s - 1`. Original steps
that leave v unchanged start after the block, with s = 0, and keep it: stuttering on `<<s, v>>`.
Every countdown completes: `[]<>(s = 0)`. The formula forces exactly K steps with v unchanged
before the next change of v. T4 9.2's `STUT(v, N)` is the instance `K == N'` plus an initial block.
*Pre-stuttering* (AUX 5.5) needs s to remember the count it started from, otherwise the formula is
satisfied by s constantly 0 and forces nothing. Candidate, s a pair `<<remaining, start>>`:
```
[][K \in Nat]_v  =>
  \EE s : /\ s = <<0, 0>>
          /\ [][ \/ s = <<0, 0>> /\ v' = v /\ \E n \in Nat \ {0} : s' = <<n, n>>
                 \/ s[1] \in Nat \ {0, 1} /\ v' = v /\ s' = <<s[1] - 1, s[2]>>
                 \/ /\ v' # v /\ s' = <<0, 0>>
                    /\ (K = 0 /\ s = <<0, 0>>) \/ (K # 0 /\ s = <<1, K>>) ]_<<s, v>>
```
*Soundness sketch.* Before each v-changing step n with `K_n = k > 0` insert k copies of `s_n`;
s is `<<0,0>>` on `s_n`, then `<<k,k>>, <<k-1,k>>, ..., <<1,k>>` on the copies, and the step fires
from the last copy, where K still evaluates to k. I checked only this variant. Alternatively derive
it from R-STUT applied after an R-PROPH variable that predicts K of the next v-changing step (this
places the stuttering steps after the previous change of v, and needs an initial block).

**TICK (candidate), infinite stuttering.** Goal exactly
`\EE t : (t = FALSE) /\ [][t' = ~t /\ v' = v]_t /\ []<><<TRUE>>_t`, level(v) <= 1, t not in v.
*Soundness.* rho := sigma with one copy inserted after every state; t toggles on the inserted
steps only. Infinitely many insertions, each finite: `rho ~ sigma`.

## 6. What was verified, and what was not

Verified [PROVED unless tagged]:
- Lemmas A, B, C; failure of L1 and of alpha-conversion for non-SI Tquant bodies under P3 and
  under the erratum semantics.
- Soundness of all eight rules under the corrected predicates; literal validity of R-HIST,
  R-CLOCK, R-PROPH; necessity of level(Pi) = 0 in R-PROPH as stated; non-necessity of `v' # v`.
- Time: every Now/Always combination for R-EEE and R-AAI; B6's box-closure of Tquant.
- CleanCtx at the place of use covers the place where S was proved.
- [READ] `p_gen.ml`: SUFFICES fact is Visible in its justification; alias bodies are
  `List (Refs, _)` for assertion subproofs and for siblings of SUFFICES; cited facts get an
  `Ob_support` obligation; `e_levels.ml` level rules for Sub/Tsub/Fair/Opaque/Unknown/Sequent.
- [RUN] `FreeDef.tla`, `FreeDef2.tla`, `TsubLax.tla`, `SeqAssm.tla`, `NonSIBody.tla`: every
  non-`\EE` step of the four attacks is proved by unmodified tlapm. In `SeqAssm.tla` the final
  discharge is proved by LS4 only; Zenon, SMT, Isabelle fail.

Not examined: backends B1–B7 beyond their role in F3; fingerprints; the OCaml feasibility of
unfolding and of tag preservation; `--parser sany`; INSTANCE-expanded bodies (assumed to be the
capture-avoiding instances); the pre-stuttering variants other than the one written above; T5's
machine-closure derivation. The EE rules themselves do not exist yet, so each attack is "all other
steps proved + the rule's conditions checked by hand against the design text".

## 7. Open questions

1. Which reading of an *assumption* `ASSUME NEW VARIABLE x, F PROVE G` does the project adopt?
   The pointwise one (forced by how tlapm discharges it today) makes F3's fix mandatory; the
   `\AA` reading makes every backend discharge of such an assumption a soundness obligation.
2. Parameters of kind STATE/ACTION/TEMPORAL: substitution-instance reading (G2) or arbitrary
   semantic state functions? The proofs above use the former. Under the latter there is no
   variable name guaranteed fresh for a parameter, and R-EEE/R-AAI would have to refuse any
   context assumption mentioning such a parameter.
3. Should ill-formed `\EE` bodies (F4) and ill-levelled `Sub`/`Tsub`/`Fair`/ENABLED (F2) be
   rejected once, at elaboration, for every module that uses an EE pragma, rather than inside each
   rule?
4. Is R-CLOCK meant to provide v-stuttering ticks (then TICK is required) or only a fair clock?
