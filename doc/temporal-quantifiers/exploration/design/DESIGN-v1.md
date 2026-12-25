# Design v1 — temporal quantifiers (`\EE`, `\AA`) in tlapm

Status: draft for adversarial review. Author: orchestrator. Base: upstream main 342a744, branch `claude/temporal-exists-exploration`.
Inputs: notes T1–T5, C1–C6 in `/home/user/ee-work/notes/`.

## 0. Principles

P1. **No grammar change.** Everything is written with constructs that SANY and the legacy parser accept today:
    `\EE x : F`, `ASSUME NEW VARIABLE x, ... PROVE ...`, `SUFFICES ASSUME NEW VARIABLE ...`, and pragma facts in `BY`.
P2. **Rules are checked, not trusted steps.** Each rule is a pragma (pseudo-method, like `ENABLEDrules`) whose OCaml checker
    inspects ONE obligation (full context incl. hidden hypotheses, visible facts, goal) and either rewrites the goal to TRUE or fails
    with a message. No backend is asked to believe anything about `\EE`.
P3. **Semantics**: sigma |= \EE x : F iff exists rho, tau: rho stuttering-equivalent to sigma (all variables), tau =_x rho, tau |= F
    (TLA paper (49); SS p.316 with the 2016 erratum). `\AA x : F == ~\EE x : ~F`.
P4. **Sequent semantics of tlapm** (C2 §1): `H1..Hn |- G` is read pointwise at one behaviour (suffix): if all Hi hold then G holds;
    `Always` facts hold at every later suffix. A *proved* step/theorem is valid for every behaviour satisfying the *assumptions*
    in scope where it was proved.
P5. Wherever a condition cannot be established syntactically the rule refuses (conservative). Unknown => refuse.

## 1. Two syntactic predicates

### 1.1 SI(e) — "stuttering-insensitive", computed on the obligation with fresh levels, definitions looked through regardless of visibility
- level(e) <= 1  => yes (constant or state predicate; includes ENABLED).
- Boolean connectives /\ \/ ~ => <=> , bulleted lists, IF/THEN/ELSE, CASE: all parts SI.
- `[]e`, `<>e`, `e ~> f`: parts SI.  `[][A]_v`, `<><<A>>_v` (Tsub), `WF_v(A)`, `SF_v(A)` (Fair): yes.
- rigid `\A`/`\E` (Quant): every bound domain has level <= 1 and the body is SI.
- `\EE`/`\AA` (Tquant): body SI.
- application of a *defined* operator (Ix -> Defn Operator, any visibility; INSTANCE-expanded bodies; LET): unfold (beta-normalise) and recurse.
- nested Sequent: every Fact and Bounded domain SI, goal SI.
- everything else of level >= 2 => NO. In particular: bare primes, UNCHANGED, `[A]_v` / `<<A>>_v` not under []/<>, `\cdot`, `-+->`,
  `[]A` with A of level 2, identifiers declared `NEW ACTION`, `NEW TEMPORAL` (a TEMPORAL parameter may be instantiated by a backend with any
  Boolean atom), Opaque, anything unknown.

### 1.2 SafePos(i, e) — "variable/bound index i occurs in e only in rigid-safe positions"
After full unfolding of definitions in e: i does not occur inside the argument of Prime, ENABLED, `\cdot`, UNCHANGED, Sub/Tsub/Fair
(action or subscript), any temporal operator, or as/inside an argument of an application whose head is not a builtin constant-level
operator or an (unfolded) definition — i.e. no declared operator parameter of kind /= Constant, no Opaque head.

## 2. Provenance of facts ("derived" tag)

Needed because elimination/generalisation move to another behaviour tau: every *assumption* in scope must hold on tau, whereas
derived facts and valid theorems transfer for free.

A hypothesis property `Props.derived : unit pfuncs` is attached to `Fact` hyps **at creation** in exactly these places:
 (a) module level: theorem/axiom facts and module-level USE facts (`m_gen.ml`, `m_t.ml hyps_of_modunit`);
 (b) `p_gen.use_assertion`: the fact `<n>k` standing for a proved assertion or for the SUFFICES sequent being justified;
 (c) `p_gen.gen_step Use`: the cited fact, **unless** it is an index to a step-name definition whose body is the alias
     `List (Refs, _)` of the enclosing step's assumptions.
Never tagged: hypotheses of a theorem's sequent, hypotheses added by `prove_assertion` (ASSUME, SUFFICES ASSUME, HAVE, CASE, PICK, TAKE),
the alias facts. If a tag is lost by some transformation the fact is treated as an assumption (conservative).

**CleanCtx(ob)** := every `Fact(e,_,_)` hyp of the obligation context without the `derived` tag satisfies SI(e), and every
`Fresh(_,_,_,Bounded(d,_))` has level(d) <= 1.

**DerivedSeq(ob, S)** := S is the expression of a *visible* Fact hyp carrying the `derived` tag (after `expand_defs`, the fact's
expression is the Sequent itself).

## 3. Rules

Notation: obligation `Gamma |- G` with visible facts. `x` below may be a list `x1..xn` (same order).
All comparisons are `Expr.Eq` modulo binder names after shifting to a common context.

### R-EEI-var (pragma `EEIntro`) — introduction with a variable witness
Goal `\EE x : F`. A visible fact P with P == F[v/x] where each v is a `Flex` hypothesis of the context (a declared VARIABLE or
NEW VARIABLE), the v pairwise distinct, and no v free in `\EE x : F`.
Sound in any context (renaming lemma; ENABLED included since v does not occur in F).

### R-EEI-eq (pragma `EEIntro`) — introduction with a state-function witness, equational form
Goal `\EE x : F`. A visible DerivedSeq fact S = `ASSUME NEW VARIABLE x, [](x = t) PROVE F'` (several variables: one fact
`[](xi = ti)` each, or one conjunction), with F' == F, level(t) <= 1, no xi free in any t.
Soundness: tau := sigma with x := t pointwise; tau =_x sigma; tau |= [](x = t); Gamma' (assumptions where S was proved, subset of
Gamma) holds at tau because x is not free in it and tau differs from sigma only on x (no stuttering needed); hence tau |= F.
No SI condition.

### R-EEE (pragma `EEElim`) — elimination
Goal G. Visible fact E = `\EE x : F`. Visible DerivedSeq fact S = `ASSUME NEW VARIABLE x, F' PROVE G'` with F' == F, G' == G
(G' shifted out of the binder: x not free in G' is required — check that G' has no reference to the sequent's Flex). Conditions:
CleanCtx(ob) and SI(G).
Soundness: sigma |= Gamma, E. Take rho ~ sigma, tau =_x rho, tau |= F. Assumptions of Gamma are SI and x-free so they hold at tau;
S was proved for all behaviours satisfying its scope's assumptions (subset of Gamma's), so tau |= G; G SI and x-free so sigma |= G.
Time: unchanged machinery; inside the proof of S, F has `compute_time` (Now unless box-closed).

### R-AAI (pragma `AAIntro`) — generalisation
Goal `\AA x : F`. Visible DerivedSeq fact S = `ASSUME NEW VARIABLE x PROVE F'`, F' == F. Condition: CleanCtx(ob).

### R-AAE (pragma `AAElim`) — instantiation by a variable
Goal G. Visible fact `\AA x : F` with G == F[v/x], v as in R-EEI-var (Flex, distinct, not free in the quantified formula).

### R-HIST (pragma `EEHistory`) — history-determined variable (OFR eq.(4); Merz 2016)
Goal exactly `\EE h : (h = f) /\ [][v' # v /\ h' = g]_<<h, v>>` (conjuncts of the action in either order; subscript `<<h,v>>` or
`<<v,h>>`). Conditions: h not free in f, v; level(f) <= 1; level(v) <= 1; level(g) <= 2; SafePos(h, g).
Soundness: h_0 = f(s_0); h_{i+1} = g(s_i, s_{i+1}, h_i) if v changes, else h_i. Pointwise, any context.

### R-CLOCK (pragma `EEClock`) — infinite-stuttering variable
Goal exactly `\EE t : (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t`. Closed; t_i = (i odd).

### R-PROPH (pragma `EEProphecy`, stretch goal) — one-step prophecy
Goal exactly
`(Pi # {}) /\ [][\E i \in Pi : P]_v  =>  \EE p : (p \in Pi) /\ [][v' # v /\ P[p/i] /\ p' \in Pi]_<<p, v>>`
Conditions: level(Pi) = 0; level(v) <= 1; level(P) <= 2; p (resp. i) not free in Pi, v; SafePos(i, P); the conclusion's instance is
recomputed by the checker. Soundness: p_j := CHOOSE i \in Pi : P holds at the next v-changing step at or after j (any element of Pi if
none).

Not in v1: finite stuttering variables (need genuine insertion of stuttering steps; rule shape TBD after experiments), prophecy
arrays, substitution-style witness `F[t/x]` for a state function t (requires lambdified body; the equational form replaces it),
Skolemisation-like rules (unsound for infinite sets).

## 4. Backends: opaque atoms and nested sequents

B1. **Atom identity (fixes #310 class).** `Coalesce.crypthash` keys atoms on a capture-free serialisation: bound variables by
    de Bruijn index, context hypotheses by *absolute position* in the obligation context (plus kind), never by printed names.
    Alpha-equivalent formulas => same atom.
B2. **`\EE`/`\AA` in FOL backends**: the outermost Tquant becomes `Apply (Opaque key, params)` where params are only the free
    rigid constants of order 0 (as for `[]`); flexible variables are part of the key. SMT/Zenon/Isabelle stop failing on irrelevant
    `\EE` facts and can do propositional/rigid-quantifier reasoning around them.
B3. **PTL**: unchanged architecture (whole Tquant = one atom), new key (B1). Drop the `[]\AA`/`<>\EE` commutations.
B4. **Nested sequents with declarations.**
    PTL (`ls4.ml`): a nested sequent that declares `Fresh`/`Flex` and occurs in *positive* position inside a fact (i.e. as a hypothesis
    of a hypothesis) is replaced by an opaque atom (or the fact is dropped). 
    FOL (`n_rewrite.elim_flex`, zenon, isabelle): a nested sequent binding a `Flex` x is given the first-order reading
    (`\A x, x'`) only if no modal/temporal atom inside it depends on x; otherwise the fact is dropped (goal position: fail).
B5. **ENABLED expansion** keyed on binder position, or refuse when two distinct `Flex` of the same name are in scope.
B6. Small fixes: `e_substitutive` scope:=false under Tquant; `E_eq` all CASE arms and Tquant hints by length; `e_deref` Flex in
    `reify_cx`; fingerprint of unbounded binders; SANY path `NewVariable -> Flex`; `box_closure` through Tquant with box-closed body.
B7. Fingerprints: rule name and rule outcome-relevant side conditions are part of the fingerprint; a salt/version bump invalidates
    stale results affected by B1–B6.

## 5. User-level idioms (what proofs look like)

Elimination:
```
<1>2. \EE h : H(h)                                    BY ...
<1>3. SUFFICES ASSUME NEW VARIABLE h, H(h) PROVE G    BY <1>2, EEElim
```
Introduction with a state function hbar:
```
<1>1. ASSUME NEW VARIABLE h, [](h = hbar) PROVE HSpec(h)   <proof: ordinary refinement proof using h = hbar, h' = hbar'>
<1>2. \EE h : HSpec(h)                                     BY <1>1, EEIntro
```
History variable: `<1>1. \EE h : (h = f) /\ [][v' # v /\ h' = g]_<<h,v>>  BY EEHistory`, then EEElim, ordinary proof, EEIntro (variable).
Machine closure (T5 §2.1, §4): `S(x) => \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)` via AAIntro, EEClock, EEHistory, EEElim x2, EEIntro.

## 6. Tests
Positive regression tests per rule; soundness tests (`*_stest.tla`, one false theorem per file) for every hazard in T1 §8, C2 §7,
C3 §9, C5 holes H1–H4, plus rule-specific attacks (action-level context/goal, assumption-sequent laundering via step alias,
TEMPORAL parameters, h' in g through definitions, witness term mentioning x, etc.).
