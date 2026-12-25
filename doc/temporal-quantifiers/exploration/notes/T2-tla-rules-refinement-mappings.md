# T2 — Rules for \EE / \AA, refinement mappings, substitution into ENABLED

Sources (page numbers are the printed ones unless "pdf p." is given)
- **TLA** = `tla-actions.pdf`, Lamport, *The Temporal Logic of Actions* (TOPLAS version, Nov/Dec 1993). pdf p. = printed p.
- **AL** = `existence-refinement-mappings.pdf`, Abadi & Lamport, SRC report, 14 Aug 1988. pdf p. = printed p. + 6.
- **HR** = `hiding-and-refinement.pdf`, Lamport, *Hiding, Refinement, and Auxiliary Variables*, 27 June 2019, corrected 2 Mar and 18 May 2020. pdf p. = printed p. + 1.
- **SS** = *Specifying Systems*. pdf p. = printed p. + 18. **SS-errata** = Lamport's errata of 17 Feb 2019, fetched from https://lamport.azurewebsites.net/tla/errata.pdf, copy in `specifying-systems-errata.pdf` next to this file.
- **G2** = `tla2-guide.pdf`. pdf p. = printed p. + 3.

Provenance tags
- **[SRC]** stated in the source at the cited place.
- **[DERIVED]** my own derivation, with a hand proof here. No derived claim was machine-checked and none was run through tlapm.
- **[UNCERTAIN]** needs checking.

Notation: `EE x: F`, `AA x: F` are the flexible quantifiers; `E c: F` is the rigid one. `#σ` is the paper's "natural" sign (stutter-free form). `σ[[F]]` = σ satisfies F. `F(f/x)` = substitution of f for x. `σ+n` = σ without its first n states. `σ[x:=f]` = the behavior obtained from σ by replacing, in every state s_n, the value of x by s_n[[f]].

---------------------------------------------------------------------------
## 0. What the designer must not miss

1. **E1 is a valid implication inside one behavior. E2 is only an inference between validities.** `(F => G) => ((EE x:F) => G)` is not valid (§2.3).
2. **E2 needs a side condition the paper leaves implicit: G must be stuttering-invariant, i.e. a real TLA formula.** The same holds for every hypothesis kept in the context. tlapm sequents can hold bare actions (`y' = y`), and with one of those E2 proves FALSE (§2.4).
3. **E1 is unsound if `F(f/x)` is computed by textual substitution through ENABLED** (hence also WF, SF), `\cdot`, or `-+->`. Textual substitution yields a proof of FALSE (§3.4). TLA+ *operator application* is textual, *INSTANCE* is capture-avoiding (SS §17.8). So the schema `F(e) => \EE x : F(x)` printed in G2 p. 36 is not safe if F is instantiated by an arbitrary operator and applied by β-reduction.
4. **The formal definition of ~x printed in SS p. 316 is wrong** and has two errata. Under the printed version E1 fails. Use TLA Fig. 9 (or the 2016 erratum) (§1.3).
5. **E1+E2 do not prove refinements that need history, prophecy or stuttering variables.** Extra axioms are required (§5).
6. A typographical error in TLA equation (53): barred SF is misprinted (§3.3).

---------------------------------------------------------------------------
## 1. Semantics

### 1.1 TLA definition [SRC: TLA §8.2, pp. 31-33; Fig. 9, p. 34; read from the PDF images]

    <<s0,s1,...>> =x <<t0,t1,...>>  ==  \A n \in Nat : \A 'v' # 'x' : s_n[[v]] = t_n[[v]]

    #<<s0,s1,s2,...>>  ==  if \A n \in Nat : s_n = s_0
                             then <<s0,s0,s0,...>>
                             else if s1 = s0 then #<<s1,s2,s3,...>>
                                             else <<s0>> o #<<s1,s2,...>>          (48)

    σ[[EE x : F]]  ==  E ρ,τ \in St^inf : (#σ = #ρ) /\ (ρ =x τ) /\ τ[[F]]          (49)

    σ[[E c : F]]   ==  E c \in Val : σ[[F]]                       (rigid c, Fig. 9)

Reading: first add/remove stuttering (σ to ρ), *then* change only the values of x (ρ to τ). "satisfied by a behavior σ iff we can obtain a behavior that satisfies F by first adding stuttering and then changing the values of x" (p. 33).

The definition without stuttering, (47) `E τ : σ =x τ /\ τ[[F]]`, is rejected on p. 32 because it is not stuttering-invariant (example: F requires x to change before y does).

Syntax (Fig. 9): general formulas are closed under EE, rigid E, /\ and ~. The base "formula" is a *simple TLA formula*: predicate, `[][A]_f`, ~, /\, [] (Fig. 4, p. 16). **A bare action is not a formula.** p. 33: "TLA formulas are invariant under stuttering, which means formally that #σ = #τ implies σ[[F]] = τ[[F]] for all TLA formulas F".

"It really is existential quantification because it obeys the ordinary laws... the usual rules E1 and E2 of Figure 9 are sound" (p. 33). No soundness proof is given; one is in §2.5.

### 1.2 Rigid quantification from flexible [SRC: TLA Note 16, p. 49]

    E c : F  ==  EE x : F(x/c) /\ [][false]_x      (x any flexible variable not occurring in F)

### 1.3 Specifying Systems version and its errata [SRC]

- Prose, SS p. 315: `σ ~x τ` iff σ can be obtained from τ (or vice versa) by adding/removing stuttering and changing the values of x. `σ |= EE x:F` iff `E τ : σ ~x τ /\ τ |= F`.
- Printed formula, SS p. 316 line 11: `σ ~x τ == #σ = [n \in DOMAIN #τ |-> τ_{x<-#σ[n][[x]]}]`.
- SS-errata, 5 Oct 2005 (Boute): inner term should be `(#τ[n])_{x <- #σ[n][[x]]}`.
- SS-errata, 11 Mar 2016 (Doligez), which "makes obsolete" the previous one:
  **`σ ~x τ == #(σ_{x<-{}}) = #(τ_{x<-{}})`** — erase x first, then compare modulo stuttering.

Why it matters [DERIVED]: the printed and 2005 versions force #σ and #τ to have equal length, so `EE x:F` depends on the x values already in σ. Take F = [](x=0), f = 0, and σ in which x changes once and every other variable is constant. F(f/x) = [](0=0) is true, but any τ with [](x=0) and the same other variables has a #τ shorter than #σ. So `EE x:[](x=0)` would be false and E1 would fail.

Equivalence of Fig. 9 and the 2016 erratum when F is stuttering-invariant [DERIVED]:
- (49) implies ~x: erasing x from σ and ρ keeps them stuttering-equivalent, and ρ, τ are identical once x is erased.
- Conversely, let σ_{x<-{}} and τ_{x<-{}} have the same # form. Add stuttering to both to get ρ (from σ) and τ* (from τ) whose x-erasures are equal state by state (take a common refinement of the two block structures). Then #ρ = #σ, ρ =x τ*, and τ*[[F]] by invariance of F.
- The converse uses invariance of F. For a non-invariant F the two definitions can differ. Restrict the body to TLA formulas.

### 1.4 HR version [SRC: HR §2 p. 3]
"we define it to be true for a behavior b iff there is a behavior b^ obtained by adding and/or removing stuttering steps from b such that some infinite sequence of values can be assigned to the variable queue [sic, should be v], one value for each state of the behavior b^, that makes the formula F true for b^." Same as (49).

---------------------------------------------------------------------------
## 2. The rules

### 2.1 Exact statements [SRC: TLA Fig. 9, p. 34, checked on the PDF image]

    E1.  |- F(f/x) => EE x : F              E2.   F => G
                                                  x does not occur free in G
                                                  --------------------------
                                                  (EE x : F) => G

    F1.  |- F(e/c) => E c : F               F2.   F => G
                                                  c does not occur free in G
                                                  --------------------------
                                                  (E c : F) => G

    where x is a <variable>;  f is a state function;  c is a <rigid variable>;
          e is a constant expression;  F, G are <general formula>s

Footnote 3 p. 15: "A proof rule (F, G / H) asserts that |- F and |- G imply |- H." So the premise `F => G` of E2 must be a *theorem*, not an assumption about the current behavior.

### 2.2 Side conditions

| Rule | Condition | Status |
|---|---|---|
| E1 | f is a state function: constant symbols, rigid and unprimed flexible variables, ENABLED predicates; level <= 1 | [SRC] Fig. 9. Same level bound for a VARIABLE under INSTANCE, SS §17.5.5 p. 330 |
| E1 | f contains no prime and no temporal operator | [SRC], consequence of the above. x' becomes f', and a primed f would give a double prime |
| E1 | f **may** mention x itself, and any other free variable | [DERIVED], proof §2.5. Neither source forbids it. In TLA+ syntax it cannot be the *bound* x, because the bound name is out of scope for f |
| E1 | substitution is capture-avoiding for E, EE, CHOOSE, set/function binders **and** for the implicit binders ENABLED, `\cdot`, `-+->` | ENABLED: [SRC] TLA §8.3.3; all: [SRC] SS §17.8 |
| E1 | substitution is performed after expanding every definition that can depend on x | [SRC] *Auxiliary Variables in TLA+* §2.4 p. 11 ("we must expand all definitions in Spec_2 before substituting \overline{min} for min") |
| E2 | x not free in G | [SRC] |
| E2 | x not free in G *after expanding definitions* | [DERIVED], immediate; opaque definitions must be checked |
| E2 | G stuttering-invariant (no bare action/primes outside `[][A]_v`, `<><<A>>_v`, ENABLED) | [DERIVED], §2.4. In the paper it holds because G is a <general formula> |
| E2 | extra hypotheses H kept in the context: x not free in H and H stuttering-invariant | [DERIVED], §2.6 |
| E1/E2 | F need not be boxed; F may be any TLA formula, including liveness | [SRC] "F, G are general formulas" |

### 2.3 Implication or inference

| Statement | Valid within a behavior? |
|---|---|
| E1: `F(f/x) => EE x:F` | **Yes**, axiom, for every σ. Usable under any hypotheses and under [] |
| E2 as a rule: from `|= F => G` infer `|= (EE x:F) => G` | **Yes, as a rule between validities** |
| `(F => G) => ((EE x:F) => G)`, x not in G | **No.** F: x=0, G: FALSE, σ with x=1 everywhere: F=>G true, EE x:(x=0) true, G false |
| `[](F => G) => ((EE x:F) => G)` | **No.** Same counterexample. Boxing the premise does not help, because the premise still speaks of the x of σ only |
| `(AA x: (F => G)) => ((EE x:F) => G)`, x not in G, G invariant | **Yes** [DERIVED]: correct internal form of E2 |

Consequence: a tlapm step `<1>1. F => G` whose x is a variable *already declared in the context* does not license `(EE x:F) => G` if the proof of `<1>1` used any assumption on x. The premise must be proved for a **fresh** x: `ASSUME NEW VARIABLE x, F(x) PROVE G`.

### 2.4 Counterexample: E2 with a non-TLA conclusion [DERIVED]

    F == /\ x = 0
         /\ [][ \/ x = 0 /\ x' = 1 /\ y' = y
                \/ x = 1 /\ x' = 1             ]_<<x,y>>
    G == (y' = y)                               \* a bare action, not a TLA formula

- `F => G` holds for every behavior: x=0 initially, so the first step is either the first disjunct (y'=y) or leaves <<x,y>> unchanged (y'=y).
- `EE x : F` holds for **every** behavior: add one stuttering step at the start, take x = 0,1,1,1,...
- E2 would conclude `y' = y` for every behavior, which is false. With any behavior that changes y first this gives FALSE.

Mirror version for hypotheses: `y' # y, F |- FALSE` is a correct sequent, but `y' # y, EE x:F |- FALSE` is not.

This is a must-have red-team test. The check needed is *syntactic TLA-ness* of goal and hypotheses. "Level <= 3" is not enough, and neither is "x not free". State predicates (level <= 1) are fine: stuttering-equivalent behaviors have the same first state.

### 2.5 Soundness proofs [DERIVED]

**Substitution lemma.** For f a state function, F a TLA formula, and F(f/x) computed capture-avoidingly: `σ[[F(f/x)]] = σ[x:=f][[F]]`.
Induction on F.
- State functions and actions: `(e(f/x))` at s equals e at s[x:=s[[f]]]; for primes, `(x')(f/x) = f'` and t[[f]] is the x-value of the second modified state.
- Boolean operators, rigid quantifiers: immediate after α-renaming. []: `(σ[x:=f])+n = (σ+n)[x:=f]`, which is where f being a *state* function (value depends on s_n only) is used.
- ENABLED A: right-hand side is "some state t makes <s[x:=s[[f]]], t> an A step", with t arbitrary, *not* of the form u[x:=u[[f]]]. Hence the primed variables of A must be left alone: this is why textual substitution fails (§3).
- EE y:G with y # x, y not free in f (α-rename): uses stuttering-invariance of G, to choose a common stuttering refinement of σ and of the witness for σ[x:=f] (σ may have steps that change only x and that vanish in σ[x:=f]).

**E1.** Let σ[[F(f/x)]]. Put ρ = σ and τ = σ[x:=f]. Then #σ=#ρ, ρ =x τ, and τ[[F]] by the lemma. f may mention x: only the lemma is used. No stuttering is inserted, which shows how weak E1 is: E1 alone can never prove a refinement in which the target takes more visible-variable-stuttering steps.

**E2.** Let σ[[EE x:F]], with ρ, τ as in (49). τ[[F]], and |= F => G, so τ[[G]]. As x is not free in G and ρ =x τ, ρ[[G]]. As #σ=#ρ and **G is stuttering-invariant**, σ[[G]].

### 2.6 Sequent forms [DERIVED]

Sequents are read behavior-wise: `H |- G` means every σ satisfying all of H satisfies G, for all values of declared symbols.

    (EE-R)   H |- F(f/x)                         (EE-L)   H, NEW VARIABLE z, F(z/x) |- G
             ------------- f state function               ------------------------------- z fresh for H, G, F
             H |- EE x : F                                 H, EE x:F |- G                  H, G TLA formulas

- EE-L proof: as E2, transporting H from σ to τ (invariance, z not free), then G back.
- EE-R puts no stuttering-invariance condition on H.
- z must be a genuine VARIABLE. The proof of the premise may rely on z being independent of other variables (e.g. `ENABLED (z' # y')`), which is right for a bound variable.
- If tlapm marks H as "boxed" for necessitation, note `EE x:F` is a [] formula whenever F is: `EE x:F => [](EE x:F)` is valid if `F => []F` is (proof: the suffix σ+n matches some suffix ρ+m, and τ+m satisfies F).
- `[](EE x:F) => EE x:[]F` is **not** valid. F == x=0 /\ [][x'=x+1]_<<x,y>>, y changing infinitely often: each suffix has its own x, no single x works. The converse is valid.

### 2.7 AA

- TLA paper: **no rule and no definition for AA.**
- SS §8.8 p. 110 and §16.2.4 p. 315 [SRC]: `AA x:F == ~EE x: ~F`. "This operator is hardly ever used. TLA+ does not allow bounded versions of the operators EE and AA."
- Dual rules [DERIVED from E1/E2 by negation]:

      A1.  |- (AA x:F) => F(f/x)      f state function, capture-avoiding (same warnings as E1)
      A2.  from G => F infer G => AA x:F      x not free in G, G stuttering-invariant

- Commutations [DERIVED]: `[](AA x:F) == AA x:[]F` and `<>(EE x:F) == EE x:<>F` are valid. Proof of `<>EE => EE<>`: if σ+n satisfies EE x:F through ρ,τ, prefix both with the first n states of σ. tlapm's `src/frontend/action.ml:188` and `:213` push [] through `Tquant Forall` and <> through `Tquant Exists`; those two commutations are therefore semantically right.

### 2.8 Consequences usable as lemmas

- [SRC p. 33] `(EE x: F \/ G) == (EE x:F) \/ (EE x:G)`.
- [SRC footnote 5 p. 35] `EE x,y:F` abbreviates `EE x: EE y: F`, equivalent to `EE y: EE x: F`.
- [DERIVED] Monotonicity: from |- F => G infer |- (EE x:F) => (EE x:G).
- [DERIVED] `EE x:(F /\ G) == (EE x:F) /\ G` if x not free in G and G is a TLA formula. Prove `<=` by E2 on `F => (G => EE x:(F/\G))`.
- [DERIVED] `(EE x:F) /\ (EE y:G) == EE x,y:(F /\ G)` if x not in G, y not in F.
- [SRC, *Conjoining Specifications* Appendix B2, Lemma 8 p. A-4] closure C and EE **do not commute**, but `|= C(EE x: C(M)) = C(EE x: M)`. Relevant to machine closure.

---------------------------------------------------------------------------
## 3. Substitution, primes, ENABLED, action composition

### 3.1 Primes [SRC]
- `F' == F(\A 'v' : v'/v)` for state functions/predicates (TLA (3), p. 5).
- Substituting f for x in an action replaces x by f and x' by f' (prophecy-made-simple l. 400: substituting for num in an action "means replacing num' " by the primed expression too). SS p. 337: instantiation distributes over prime, [], and all constant operators.
- Equality trap, TLA Note 3 p. 47: `(x = y) => (x' = y')` is not valid. Rewriting with an equality true in the current state is not allowed under ', [], ENABLED.

### 3.2 ENABLED [SRC]
- Semantics: `s[[Enabled A]] == E t \in St : s[[A]]t` (TLA (5), p. 6).
- Syntactic form: `Enabled A == E c1,...,cn : A(c1/v1', ..., cn/vn')`, where v1..vn are all flexible variables in A and c_i are **new rigid variables** (p. 6). Primed variables are thus bound.

### 3.3 Barring does not distribute over ENABLED, WF, SF [SRC: TLA §8.3.3, pp. 37-38]
Correct expansion, eq. (53):

    bar(WF_g(M)) == []<>~bar(Enabled <M>_g)  \/  []<><bar M>_{bar g}

The printed second line is `bar(SF_g(M)) == []<>~bar(Enabled <M>_g) \/ <>[]<bar M>_{bar g}`. **This is a misprint** (checked on the PDF image): Fig. 4 p. 16 defines SF as `[]<><A>_f \/ <>[]~Enabled <A>_f`, so it must read

    bar(SF_g(M)) == <>[]~bar(Enabled <M>_g)  \/  []<><bar M>_{bar g}

Counterexample to distribution (p. 38): M = (x'=x) /\ (y'#y), g = <<x,y>>, bar x = bar y = z. Then bar(Enabled <M>_g) = true, but Enabled <bar M>_{bar g} = Enabled ((z'=z) /\ (z'#z)) = false.
"In general, the primed variables in the action <M>_g are not free variables of the expression Enabled <M>_g, so we can't obtain bar(Enabled <M>_g) from Enabled <M>_g by blindly barring all variables."

Rules WF2/SF2 (Fig. 5, p. 17) carry bars: "sound when bar M is any action, bar g any state function, and bar(Enabled <M>_g) **any predicate** — assuming that bar(WF_g(M)) and bar(SF_g(M)) are defined by (53)". So the barred ENABLED may be treated as an opaque state predicate EM.

SS §8.9.4 pp. 114-115: replacing WF_v(A) by WF_{bar v}(bar A) "does give the right result" for mappings that occur in practice, but not in general. (tlapm note: `library/TLAPS.tla` contains, *after* the module terminator and marked obsolete/unsound, RuleWF2/RuleSF2 whose third premise is `P /\ EM => ENABLED A` where the paper has `Enabled <A>_f`. Do not revive those texts as they stand.)

To be safe, compute the ENABLED predicate first, then substitute, using
1. Enabled(A \/ B) == Enabled A \/ Enabled B
2. Enabled(P /\ A) == P /\ Enabled A, P state predicate
3. Enabled(A /\ B) == Enabled A /\ Enabled B, if no variable is primed in both
4. Enabled(x' = exp) == TRUE, Enabled(x' \in exp) == (exp # {}), exp a state function

### 3.4 The full TLA+ substitution algorithm [SRC: SS §17.8, pp. 334-338, plus errata]
"The primed variables in A are really bound identifiers" (p. 335). To compute bar(e), for q_i <- e_i:

0. Errata (Yuan Yu, 2002), before anything else inside A, B, C: rewrite `UNCHANGED v` to `v'=v`, `[e]_v` to `e \/ (v'=v)`, `<<e>>_v` to `e /\ (v'#v)`. Otherwise the implicit primes are missed.
1. Replace each `F -+-> G` by the explicit formula (17.8), p. 337.
2. Innermost first, for each declared variable x of the instantiated module:
   - in `ENABLED A`: replace each **primed** occurrence of x in A by a new symbol `$x'`;
   - in `B \cdot C`: replace each **primed** occurrence of x in B and each **unprimed** occurrence of x in C by a new `$x`.
3. Replace each q_i by e_i.

`\cdot` semantics (SS p. 313): `<s,t>[[A \cdot B]] == E state u : <s,u>[[A]] /\ <u,t>[[B]]`. The intermediate state is bound.

**INSTANCE is not operator application** (SS p. 336): with A == (u'=u)/\(v'#v), B(d) == ENABLED d, C == B(A), and u,v <- x, `I!C` is TRUE while `I!B(I!A)` is FALSE.

### 3.5 Consequence: textual E1 proves FALSE [DERIVED]
Simplest instance:

    F(x) == ~ ENABLED (x' # y')          witness f = y
    textual F(y) = ~ ENABLED (y' # y') = TRUE
    EE x : ~ENABLED (x' # y')  is FALSE  (values of x' and y' can always be chosen different)

Fairness instance, closer to real use:

    F(x) == WF_<<x,y>>( x' = x /\ y' # y )      witness f = y
    textual F(y) = TRUE  (action is contradictory, never enabled)
    correct F(f/x): infinitely many steps that change y
    EE x : F(x) fails on any behavior in which y is eventually constant

So `\EE x : F(x)` must be proved from the capture-avoiding instance, never from `F(y)` obtained by β-reduction. G2 p. 36 announces

    THEOREM ASSUME NEW TEMPORAL F(_), NEW STATE e  PROVE F(e) => \EE x : F(x)

"that justifies proofs by refinement mappings". With F an unrestricted operator argument this is unsound by the example above. It is sound if (option A) the implementation computes F(e) by the §3.4 algorithm, or (option B) F is rejected whenever x occurs under ENABLED/WF/SF/`\cdot`/`-+->` in primed position after expansion.

Safe pattern: parametrized INSTANCE. If `I(q) == INSTANCE M` with q instantiating M's variable q, §3.4 has already renamed the bound `q'` to `$q'` in `I(q)!Spec`. Then β-applying `I(f)!Spec` replaces only the free occurrences and is the right instance. E1 on `\EE q : I(q)!Spec` with witness `I(f)!Spec` is therefore sound, provided tlapm's treatment of ENABLED in INSTANCE is right.

What I saw in tlapm by reading, not running (commit 3d9a552):
- `src/expr/e_subst.ml` `app_expr` (l. 30 ff.) has no special case for ENABLED or `\cdot`: it is textual.
- `src/module/m_elab.ml` `lambdify_enabled_cdot` (l. 269 ff.), called in `instantiate` (l. 600-601), rewrites ENABLED and `\cdot` before instance substitution; instantiating a module that uses `-+->` is refused (l. 602-613).
- So INSTANCE looks protected and plain operator application does not. [UNCERTAIN: whether lambdify is complete was not tested.]
- `src/frontend/action.ml:169` asserts false on `Tquant` under prime; `src/backend/ls4.ml:285` and `zenon.ml:299` reject `Tquant`.

---------------------------------------------------------------------------
## 4. Proving (EE x : F) => (EE y : G)

### 4.1 Standard derivation [SRC: TLA §8.3.1-8.3.2, pp. 35-36, eq. (51)]
Goal: `(EE x1..xm : Ψ) => (EE y1..yn : Φ)`. Choose state functions bar y1..bar yn over the variables of Ψ (the **refinement mapping**), let bar Φ = Φ(bar y1/y1,...,bar yn/yn).

    1. |- F => G(f/y)                     proof obligation in simple TLA (INV1, TLA2, WF2/SF2)
    2. |- G(f/y) => EE y : G              E1
    3. |- F => EE y : G                   1, 2, propositional logic
    4. x not free in (EE y : G)           side condition
    5. |- (EE x : F) => (EE y : G)        3, 4, E2

Side conditions, all of them:
- f is a state function; it **may and normally does mention x**. x disappears because the conclusion of step 3 is EE y:G, not G(f/y). **E2 cannot be applied to step 1 directly**, since x is free in G(f/y).
- x not free in EE y:G. If the two specs share an internal name, rename one first.
- G(f/y) uses the capture-avoiding substitution (§3.4), in particular for WF/SF conjuncts.
- y may occur free in f only if it denotes an outer variable, i.e. rename the bound y first.
- Step 5 needs steps 1-3 as theorems (or proved for a fresh x under x-free TLA hypotheses).
- Several y: use *simultaneous* substitution. Obtain it from repeated E1 by first renaming y1..yn to names that occur in no f_i.

Shape of step 1 when Φ = Init /\ [][N]_w /\ Fair (p. 36): prove Init_Ψ => bar(Init_Φ); step simulation by TLA2, `[P]_u => [bar N]_{bar w}`; fairness by WF2/SF2 against the barred formulas (53).

Example (pp. 30-36): memory interface; `bar memory(m) == IF cache(m) = ⊥ THEN main(m) ELSE cache(m)` (checked on the PDF image, p. 35; ⊥ means "not in the cache").

### 4.2 What HR is, and how it writes this in TLA+ [SRC: HR]
A 22-page tutorial note. Lamport's stance: EE "provided no nourishment and should be left behind"; it is used "to help explain the meaning of refinement". p. 20: "While there is no problem reasoning about EE, there is little incentive to implement it in TLAPS."

- `EE queue : Spec` is **illegal** in a module where queue is declared (p. 3). Write

      VARIABLE op
      FI(queue) == INSTANCE FIFO
      \EE queue : FI(queue)!Spec

- Abstract theorem (p. 5): `THEOREM Spec => \EE queue : FI(queue)!Spec`.
- What is actually checked (p. 7, (6)-(7)): `F == INSTANCE FIFO WITH queue <- qG \o qP`, `THEOREM Spec => F!Spec`.
- Meaning of F!P (p. 7): "F!P is true for a behavior b iff formula P is true for the behavior b~ obtained from b by replacing the value of queue in each state of b by the value of qG o qP." This is the substitution lemma of §2.5.
- General case (8)-(9), pp. 8-10: prove `Spec2 => (Spec1 WITH v_i <- exp_i)` to get `Spec2 => EE v1..vk : Spec1`.
- Refinement of visible variables too, §5 p. 21, (16)-(17): implementation under a mapping that also substitutes for observable variables. (17) needs no EE.
- With auxiliary variable a (pp. 10-11): from `Spec2^a => EE inputs:Spec1` (11) infer `(EE a:Spec2^a) => EE inputs:Spec1` (12) by E2 (a not a variable of Spec1), then use `(EE a:Spec2^a) == Spec2` to get (10). **The direction needed is `Spec2 => EE a:Spec2^a`.**
- Limitation noted p. 4: hiding queue in a spec whose op does not change on a repeated operation makes repeated operations indistinguishable from stuttering. Fix: a component of op that alternates.

Typos in HR to avoid copying: Fig. 8 p. 15 `qPbar` uses `End(seq)` where `seq` is undeclared and must be `queue`; Fig. 9 p. 16 defines `PuP` but uses `PutP`.

### 4.3 Proposed TLAPS shape [DERIVED, syntax not run]

    HI(q) == INSTANCE FIFO WITH queue <- q
    THEOREM Spec => \EE q : HI(q)!Spec
    <1>1. Spec => HI(qG \o qP)!Spec      \* ordinary refinement proof
    <1>2. HI(qG \o qP)!Spec => \EE q : HI(q)!Spec     \* EE-R
    <1>.  QED BY <1>1, <1>2

    \* left elimination
    <1>1. ASSUME NEW VARIABLE a, SA(a)!Spec  PROVE  \EE q : HI(q)!Spec
    <1>2. (\EE a : SA(a)!Spec) => \EE q : HI(q)!Spec  BY <1>1     \* EE-L

---------------------------------------------------------------------------
## 5. Incompleteness of E1 + E2 and what to add

### 5.1 Statement [SRC: TLA §8.3.2, p. 37]
"Does the validity of (51) imply the existence of a refinement mapping such that Ψ => bar Φ is valid? The answer is no; a refinement mapping need not exist." Example: Φ => EE sem,pc1,pc2 : Ψ. One must find Φ^hp with `EE h,p : Φ^hp == Φ`, then map Φ^hp. "The completeness theorem of Abadi and Lamport shows that, under certain reasonable assumptions about Φ and Ψ, if (51) is valid, then one can in principle add auxiliary variables".

`Φ => EE h:Φ^h` itself is out of reach of E1 when h must depend on the past: E1's witness is a function of the current state, and a behavior can return to the same state with two different histories [DERIVED]. So **adding an auxiliary variable needs its own axiom or rule.**

Three reasons a mapping can fail to exist (AL §1.2, pp. 3-5): target keeps history the source does not (history variable); target chooses earlier than the source (prophecy variable); target "runs slower" (stuttering, which AL fold into prophecy variables).

### 5.2 AL definitions [SRC]
Specification S = (Σ, F, N, L): state space Σ ⊆ Σ_E × Σ_I, initial states F, next-state relation N, supplementary property L closed under stuttering. Machine property M = behaviors of the state machine (stuttering allowed); complete property P = M ∩ L; visible property O = Γ(Π_E(P)), Γ = closure under stuttering.

**Refinement mapping** f : Σ1 -> Σ2 (§2.4, p. 11):
- R1. Π_E(f(s)) = Π_E(s).
- R2. f(F1) ⊆ F2.
- R3. <s,t> ∈ N1 implies <f(s),f(t)> ∈ N2 or f(s)=f(t).
- R4. f(P1) ⊆ L2 — P1, not L1: the source's safety part may be used.
Prop. 1: a refinement mapping implies implementation.

**History variable** (§5.1, pp. 20-21), S^h = (Σ^h,F^h,N^h,L^h):
- H1. Σ^h ⊆ Σ × Σ_H.
- H2. Π_[H](F^h) = F.
- H3. <(s,h),(s',h')> ∈ N^h implies <s,s'> ∈ N or s=s'.
- H4. <s,s'> ∈ N and (s,h) ∈ Σ^h implies some h' with <(s,h),(s',h')> ∈ N^h.
- H5. L^h = Π_[H]^-1(L).
Prop. 4: S^h and S define the same visible property.

**Prophecy variable** (§5.2-5.3, pp. 22-26):
- P1. Σ^p ⊆ Σ × Σ_P.
- P2'. F^p = Π_[P]^-1(F). With stuttering, P2: (a) Π_[P](F^p) ⊆ F; (b) for all (s,p) ∈ Π_[P]^-1(F) there are p0,...,pn=p with (s,p0) ∈ F^p and <(s,pi),(s,pi+1)> ∈ N^p.
- P3. as H3.
- P4'. **backward**: <s,s'> ∈ N and (s',p') ∈ Σ^p implies some p with <(s,p),(s',p')> ∈ N^p. With stuttering, P4: some p, p'0,...,p'n=p' with <(s,p),(s',p'0)> ∈ N^p and <(s',p'i),(s',p'i+1)> ∈ N^p.
- P5. L^p = Π_[P]^-1(L).
- **P6. For all s ∈ Σ, Π_[P]^-1(s) is finite and nonempty.**
Prop. 5: same visible property. The proof uses König's Lemma.
P6 is necessary: with infinitely many predictions per state, the counter example of p. 24 loses the non-terminating behavior, i.e. the variable silently adds a liveness condition. **A rule for prophecy variables that omits P6 is unsound.**

### 5.3 Completeness theorem [SRC: AL §7, Theorem 2, p. 30]
"If the machine-closed specification S1 implements the internally continuous, fin specification S2, then there is a specification S1^h obtained from S1 by adding a history variable and a specification S1^hp obtained from S1^h by adding a prophecy variable such that there exists a refinement mapping from S1^hp to S2."

- **S1 machine closed** (§2.3 p. 10): M1 = closure(M1 ∩ L1). The liveness part adds no safety.
- **S2 fin = finite invisible nondeterminism** (Def. 1, p. 14): for all η ∈ O, n >= 0, the set {#(σ|m) : m>0, σ ∈ P, Π_E(σ|m) ≃ η|n} is finite.
- **S2 internally continuous** (Def. 2, p. 29): for any σ, if Π_E(σ) ∈ O and σ ∈ closure(P) then σ ∈ P. Safety properties are internally continuous (p. 30).

Limits
- The converse fails (p. 34); hypotheses are sufficient, not necessary.
- fin and internal continuity can be dropped by replacing P6 with "S^p has the same visible behaviors as S" (p. 35), but that condition "is precisely the type of condition we are trying to prove in the first place".
- Purely semantic: "We do not know what languages can describe the necessary auxiliary variables and resulting refinement mappings" (p. 36).
- Safety alone: Theorem 1 (§4, p. 18) lets one prove the safety parts separately if S1 is machine closed and M2 is fin.
- In TLA: relative completeness for formulas (51) when Φ, Ψ are Init /\ [][N]_v /\ F with F a conjunction of WF/SF and Φ machine closed (TLA p. 37).
- HR p. 19 states completeness informally for history + stuttering + prophecy with an infinite-sequence prophecy variable and says the result is "of only theoretical interest".

### 5.4 Candidate axioms to complete E1+E2 [DERIVED — candidates, need independent review]
They are valid formulas (no premise), so they compose with any sequent. h, s, x are the bound variables.

**HIST.** f, v state functions without h; g a transition function in which h may occur unprimed but h' does not occur:

    |- EE h : h = f /\ [][ v' # v /\ h' = g ]_<<h,v>>

Proof: take ρ = σ; h_0 = s_0[[f]]; h_{n+1} = h_n if v is unchanged at step n, else g on that step. Every step satisfies the bracket. No stuttering needed.
The conjunct `v' # v` matters. With only `[][h'=g]_<<h,v>>`, h could change while v does not, and `[][N]_v /\ [][h'=g]_<<h,v>>` would not give `[][N /\ h'=g]_<<h,v>>`. With it, `Init /\ [][N]_v /\ L => EE h : (Init /\ h=f) /\ [][N /\ h'=g]_<<h,v>> /\ L` follows for h-free L (fairness carried over unchanged).
"h' does not occur" includes occurrences under definitions. If h' were allowed, `h' = h'+1` style recursions would make the axiom false.

**CHOICE.** F(c) a TLA formula with rigid c, x not free in F:

    |- [](E c : F(c)) => EE x : [](E c : c = x /\ F(c))

Proof: ρ = σ; x_n = some c with σ+n[[F(c)]]; x not free in F gives the claim for each suffix. It yields a prophecy variable from any temporal prediction, e.g. `EE x : []((x = TRUE) <=> G)` for x-free TLA G. No finiteness condition: the value is *defined* from the actual future, not guessed by a state machine. It may cover part of what P6-style prophecy rules do.

**STUT.** v state function without s; g a transition function in which **neither s nor s' occurs** (s in g would also make the hypothesis below speak of an outer s); g Nat-valued on every step that changes v:

    |- [][g \in Nat]_v => EE s : /\ s = 0
                                 /\ [][ \/ s = 0 /\ v' # v /\ s' = g
                                        \/ s > 0 /\ v' = v /\ s' = s-1 ]_<<s,v>>
                                 /\ []<>(s = 0)

Proof: ρ = σ with g(step) stuttering steps inserted after each v-changing step; s counts down on them. Each block is finite, hence []<>(s=0).
This is the only one of the three that uses the stuttering in (49).

UNCERTAIN: whether E1 + E2 + HIST + CHOICE + STUT is complete relative to simple TLA for formulas (51). HR p. 19's argument suggests so. Not proved here. The concrete rules of *Auxiliary Variables in TLA+* and *Prophecy Made Simple* are outside this note.

---------------------------------------------------------------------------
## 6. Red-team tests this note suggests

Each must be **rejected**:
1. §2.4: E2 with goal `y' = y`; and the mirror with hypothesis `y' # y`.
2. §3.5: E1 with `~ENABLED (x' # y')`, witness y; the WF instance; the same through a defined operator `F(_)`, a LAMBDA, a LET, and `\cdot`.
3. E2 where G mentions x, directly and through a hidden/opaque definition.
4. E2 premise proved for a context variable x under an assumption such as x = 0 (§2.3).
5. E1 with a witness of level 2 (`y'`) or level 3 (`[]P`).
6. `[](\EE x:F) => \EE x:[]F` (§2.6).
7. Capture: EE x : EE y : G with a witness for x that mentions an outer y.
8. E1 used with a CONSTANT witness position reversed: from `\EE x:[](x=y)` (true) derive `\E c:[](c=y)` (false when y changes).
9. HIST with h' in g; CHOICE with x free in F; STUT with s in g.

Each should be **accepted**: §4.1 derivation with f mentioning x; footnote-5 swap; `\/` distribution; AA duals.

## 7. Uncertain points
- Whether tlapm's `lambdify` implements §3.4 completely (nested ENABLED, `\cdot`, UNCHANGED and subscripts per the erratum). Only read, not tested.
- Whether tlapm fully supports parametrized instances `I(q) == INSTANCE M` whose parameter instantiates a VARIABLE and then appears under `\EE`. Not tested.
- How tlapm decides that a goal or hypothesis is a TLA formula rather than a bare action. Condition of §2.4 depends on it.
- §5.4 axioms: hand proofs only.
