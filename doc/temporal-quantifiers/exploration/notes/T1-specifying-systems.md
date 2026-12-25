# T1 - Temporal quantification in *Specifying Systems* (SS) and *TLA+2: A Preliminary Guide* (G2)

Conventions
- `SS p.N` = printed page N of Specifying Systems; **PDF page = N + 18** (up to at least p.338). `G2 p.N`: PDF page = N + 3.
- `\EE`, `\AA` = temporal (flexible) quantifiers; `\E`, `\A` = ordinary (rigid/constant) quantifiers.
- `~` in `s ~x t` below is the book's relation "sim-x"; `nat(s)` is the book's natural-sign operator (stuttering removal).
- **[BOOK]** = stated in the source. **[ERRATA]** = Lamport's official errata, https://lamport.azurewebsites.net/tla/errata.pdf (17 Feb 2019), fetched for these notes. **[DERIVED]** = argued by the author of these notes, by hand, NOT in the source and not machine-checked. **UNCERTAIN** = flagged.
- Formulas in SS p.110, 154-155, 312-316, 323, 335-337 and G2 p.35-36 were checked visually on the PDF pages, not only on the txt.

---
## 0. Five things the designer must not miss

1. **The printed formal definition of `\EE` (SS p.316) is wrong**, and officially corrected in the errata. Use the corrected one (section 2.3). Under the printed one, even `\EE x : [](x = 0)` is not valid and rule E1 is unsound.
2. **SS states no introduction/elimination inference rules for `\EE`**; it gives only the witness explanation (SS p.62-63) and three equivalences (SS p.154-155). E1/E2 come from the TLA paper (TOPLAS version, Fig. 9, printed p.34, §8.2; PDF p.34 of tla-actions.pdf). G2 p.36 gives only the intro rule, as something they "would like to add".
3. **Witness substitution must be capture-avoiding under `ENABLED`** (and `WF`, `SF`, `\cdot`, `-+->`). SS p.335-338 defines this for `INSTANCE` only; ordinary operator application (beta reduction, SS p.326) is *naive* and *does* capture (SS p.336 example). Hence G2's rule `F(e) => \EE x : F(x)` is **unsound for an arbitrary defined/LAMBDA operator F** (section 4.3), but sound for the `Inner(q) == INSTANCE ...` idiom.
4. **Elimination needs stuttering-invariant context and goal.** With an action-level hypothesis or goal (e.g. `y' # y` as a step assertion, legal in TLAPS proofs), eliminating `\EE` is unsound (counterexample in 4.5).
5. The bound identifier is a **VARIABLE**: not a constant (that is what TAKE/PICK/WITNESS declare, G2 p.25-30) and not a STATE (G2 p.5-6 `ENABLED (x' # y')` example).

---
## 1. Informal account

### 1.1 SS §4.3 Hiding the Queue (p.41) [BOOK]
> "In TLA, we hide a variable with the existential quantifier \EE of temporal logic. The formula \EE x : F is true of a behavior iff there exists some sequence of values - one in each state of the behavior - that can be assigned to the variable x that will make formula F true. (The meaning of \EE is defined more precisely in Section 8.8.)"

This is only approximate: it omits stuttering (see 1.2, 2.2).

The idiom. `\EE q : Spec` cannot be written in InnerFIFO, "because q is already declared there, and a formula \EE q : ... would redeclare it". Instead:
```
---- MODULE FIFO ----
CONSTANT Message
VARIABLES in, out
Inner(q) == INSTANCE InnerFIFO
Spec == \EE q : Inner(q)!Spec
```
where the instance abbreviates `WITH q <- q, in <- in, out <- out, Message <- Message`: the *variable parameter* q of InnerFIFO is instantiated with the *definition parameter* q of Inner. So the bound variable of `\EE` is passed as argument of a parametrized instance; **`Inner(q)!Spec` (operator `Inner!Spec` applied to q) is the canonical body shape** and the prover must handle it.

SS §4.2.1-4.2.3 (p.37-40): INSTANCE is substitution on the "real" (fully expanded) definition, every parameter must be substituted, implicit `p <- p`.

### 1.2 SS §8.8 Quantification (p.109-110) [BOOK]
- Rigid: `s |= (\A r : F) == \A r : (s |= F)`; `s |= (\A r \in S : F) == (\A r \in S : s |= F)` and same for `\E`, S a **constant** set. r "is declared to be a constant in formula F"; "The expression S lies outside the scope of the declaration of r". For nonconstant S "it's better to write \E r : (r \in S) /\ F explicitly". `CHOOSE r : F` is illegal for temporal F.
- `\EE`: "In the formula \EE x : F, the symbol x is **declared to be a variable in F**." Example: `\EE x : [](x \in y)` asserts y is always nonempty; x may differ in each state.
- > "The precise definition of \EE is a bit tricky because [...] the formula \EE x : F should be invariant under stuttering. Intuitively, \EE x : F is satisfied by a behavior s iff F is satisfied by a behavior t that is obtained from s by adding and/or deleting stuttering steps and changing the value of x."
- `\AA x : F == ~ \EE x : ~F`. "This operator is hardly ever used. TLA+ does not allow bounded versions of the operators \EE and \AA."
- Footnote 5: logicians say *flexible variable* / *rigid variable*.

### 1.3 Syntax
- Grammar SS p.281: `Tok({"\A","\E","\AA","\EE"}) & CommaList(Identifier) & tok(":") & G.Expression`. So `\EE x, y : F` is legal; no tuples, no `\in` bounds (those are in the `{"\A","\E"} & CommaList(G.QuantifierBound)` production only).
- Table 4, SS p.269, lists `\EE x : F` "Temporal existential quantification (hiding)" and `\AA x : F` among the temporal operators.
- `\EE x, y : F` = `\EE x : \EE y : F`, order irrelevant: stated in tla-actions footnote 5, as consequence of E1, E2; SS itself uses multi-variable `\EE` (e.g. (8.42), p.62, p.337) without defining the abbreviation.

---
## 2. Formal semantics (SS §16.2, plus errata)

### 2.1 Preliminaries [BOOK]
- State = function whose domain is **the set of all variable names** (p.311, 313). `s[[x]]` value of x in s.
- `<<s,t>>[[e']] == t[[e]]`, for state function e (p.313).
- `s[[ENABLED A]] == \E_state t : <<s,t>>[[A]]` (p.313): quantifies over whole next states, i.e. over all primed variables, *including a variable bound by an enclosing `\EE`*.
- `<<s,t>>[[A \cdot B]] == \E_state u : <<s,u>>[[A]] /\ <<u,t>>[[B]]` (p.313).
- Behavior = function from Nat to states. `s^{+n} == [i \in Nat |-> s[i+n]]`. F valid iff `s |= F` for all behaviors s (p.315).
- `s |= []F == \A n \in Nat : s^{+n} |= F`; `s |= [][A]_e == \A n \in Nat : <<s[n], s[n+1]>>[[ [A]_e ]]`; `<><<A>>_e == ~[][~A]_e` (p.315).
- `<>F == ~[]~F`; `WF_e(A) == []<>~(ENABLED <<A>>_e) \/ []<><<A>>_e`; `SF_e(A) == <>[]~(ENABLED <<A>>_e) \/ []<><<A>>_e`; `F ~> G == [](F => <>G)` (p.314).
- An action, *read* as temporal formula, is true of s iff the first two states form an A step (p.89, 314). This is **not** a legal TLA formula and is not stuttering invariant (p.90).

**Stuttering invariance** (SS p.90): F "is invariant under stuttering iff adding or deleting a stuttering step to a behavior s does not affect whether s satisfies F". "TLA allows you to write only temporal formulas that are invariant under stuttering". State predicates and `[][N]_v` are; preserved by `[]`, booleans, `\A x \in S`. A raw action, `[A]_v` alone, and `[]A` are not.

### 2.2 Informal precise definition (SS p.314-315) [BOOK]
> "we first define nat(s) to be the (possibly finite) sequence of states obtained by removing from s all stuttering steps - that is, by removing any state that is the same as the previous one. We then define s ~x t to be true iff nat(s) and nat(t) are the same except for the values that their states assign to the variable x. Thus, s ~x t is true iff s can be obtained from t (or vice-versa) by adding and/or removing stuttering steps and changing the values assigned to x by its states. Finally, \EE x : F is defined to be true for a behavior s iff F is true for some behavior t such that s ~x t."

[DERIVED] The first and the second ("Thus") characterisations are NOT equivalent; the first is the erroneous one, the second is the intended one.

### 2.3 Formal definition (SS p.316) and its correction
[BOOK, first printing]
```
nat(s) == LET f[n \in Nat] == IF n = 0 THEN 0
                              ELSE IF s[n] = s[n-1] THEN f[n-1] ELSE f[n-1] + 1
              S == {f[n] : n \in Nat}
          IN  [n \in S |-> s[CHOOSE i \in Nat : f[i] = n]]
s ~x t   == nat(s) = [n \in DOMAIN nat(t) |-> t_{x <- nat(s)[n][[x]]}]      \* WRONG
s |= \EE x : F  ==  \E_behavior t : (s ~x t) /\ (t |= F)
\E_behavior s : F == \E s : IsABehavior(s) /\ F
```
(`s_{x<-v}` = state s with x set to v.) The line for `~x` is ill-typed as printed (`t` instead of `nat(t)[n]`), and:

[ERRATA] **"page 316, line 11. The definition of ~x should be**
```
s ~x t  ==  nat(s_{x<-{}}) = nat(t_{x<-{}})
```
**where r_{x<-{}} is the behavior obtained from a behavior r by replacing each of its states s with s_{x<-{}}. (We can replace {} by any constant.) This makes obsolete the following erratum on the same line."** (reported by Damien Doligez, 11 March 2016). The obsolete 2005 erratum (Boute) was `s ~x t == nat(s) = [n \in DOMAIN nat(t) |-> (nat(t)[n])_{x <- nat(s)[n][[x]]}]`; it only repairs the typing, not the concept.

**=> Reference semantics to use:** erase x first, *then* remove stuttering:
`s |= \EE x : F` iff there is a behavior t with `t |= F` and `nat(s_{x<-{}}) = nat(t_{x<-{}})`.

[DERIVED] Why the printed version fails. Let s be a behavior where only x changes, infinitely often. Any t satisfying `[](x=0)` and agreeing with s off x is constant, so nat(t) has length 1 whereas nat(s) is infinite: not `s ~x t`. So `\EE x : [](x=0)` would be false of s, although its instance `[](0=0)` is true: E1 fails, and the truth of `\EE x : F` would depend on the *hidden* variable x. Dually `\EE x : (x=0) /\ <>(x=1)` would be false on a totally stuttering behavior. With the corrected definition both formulas are valid.

[DERIVED] Equivalence with the TLA paper. tla-actions (49), p.33: `s[[\EE x : F]] == \E r, t : (#s = #r) /\ (r =_x t) /\ t[[F]]` ("first adding stuttering and then changing the values of x"). For stuttering-invariant F this coincides with the corrected SS definition: given t with equal erased-destuttered forms, stretch the matching blocks of s and t to equal lengths (stuttering of the whole states) to get r and t' with `r =_x t'`, and `t' |= F` by invariance. For non-invariant F they may differ; F must be invariant by the level rule (section 3).

[DERIVED] Consequences of the corrected definition:
- (a) `~x` is an equivalence relation. Truth of `\EE x : F` does not depend on x.
- (b) `\EE x : F` is stuttering invariant (since stuttering-equivalent s, s' have the same `nat(._{x<-{}})`).
- (c) Suffix property: if `s ~x t`, then for each n there is m with `s^{+n} ~x t^{+m}`, and vice versa. Prefix property: if `s^{+n} ~x t`, then `(s[0..n-1] followed by t) ~x s`.

### 2.4 `\AA` (SS p.110, 315) [BOOK]
`\AA x : F == ~(\EE x : ~F)`. So s satisfies it iff every t with `s ~x t` satisfies F.

### 2.5 `-+->` (SS p.156-157, 315-316, 337) [BOOK]
```
s |= F -+-> G ==
  LET PrefixSat(n, H) == \E_behavior t : /\ \A i \in 0..(n-1) : t[i] = s[i]
                                         /\ t |= H
  IN  /\ s |= F => G
      /\ \A n \in Nat : PrefixSat(n, F) => PrefixSat(n+1, G)
```
And its `\EE`/`\AA` expression, (17.8) SS p.337, with **x** = tuple of *all declared variables*, `b`, hatted variables fresh:
```
\AA b : ( /\ (b \in BOOLEAN) /\ [][b' = FALSE]_b
          /\ \EE ^x1,...,^xn : ^F /\ [](b => (x = ^x)) )
        => \EE ^x1,...,^xn : ^G /\ (x = ^x) /\ [][b => (x' = ^x')]_<<b,x,^x>>
```
This is the book's only substantive use of `\AA`, and shows how finite-prefix statements (closure, hence machine closure) are internalized with `\AA`/`\EE` (see 5.2).

---
## 3. Levels and legality (SS §17.2, p.321-324)

[BOOK] Levels: 0 constant, 1 state, 2 transition (action), 3 temporal. "An expression of any level can be considered to be an expression of a higher level, except that a transition-level expression is not a temporal-level expression" (footnote 2: a level-2 expression that is not a state-level one).

Rules quoted from p.323:
- "e' is level-correct and has level 2 iff e is level-correct and has level at most 1." (even for constant e, fn 4)
- "ENABLED e is level-correct and has level 1 iff e is level-correct and has level at most 2."
- "\E x : e is level-correct and has level l iff e is level-correct and has level l, when x is considered to be a declared **constant**."
- **"\EE x : e is level-correct and has level 3 iff e is level-correct and has any level other than 2, when x is considered to be a declared variable."**

`\AA`: not listed ("There are similar rules for the other TLA+ operators"); the same rule follows from its definition [DERIVED].

Consequences
- Body level allowed: 0, 1 or 3; **never 2**. Result is always 3, even for `\EE x : x = y`.
- `\EE` can therefore never occur inside `'`, `ENABLED`, `UNCHANGED`, `[A]_v`, `<<A>>_v`, `\cdot`, nor WF/SF arguments. [DERIVED]
- The rule for `\E x : e` admits l = 3: rigid quantification of temporal formulas containing `\EE` is legal.
- "level-correctness of a basic expression does not depend on the levels of the declared identifiers. In other words, an expression e is level-correct when c is declared to be a constant iff it is level-correct when c is declared to be a variable" (p.323). A lambda expression is level-correct iff its body is with parameters declared **constant** (p.324). So a definition like `F(v) == ENABLED (v' = 0)` is legal.
- WF/SF/ENABLED on non-Boolean values: SS p.313-314 warns that ENABLED (b /\ ...) need not equal b for non-Boolean b.

### 3.1 INSTANCE legality (SS §17.5.5, p.330-331)
`I(p1..pm) == INSTANCE N WITH q1 <- e1,...,qn <- en`:
- implicit `Op <- Op` for all undeclared substitutions; each `ei` well-formed in context D = CC + **constant-level** declarations of the pi.
- If N is not a constant module: `qi` constant operator => `ei` must have constant level; `qi` VARIABLE => `ei` **level 0 or 1**.
- Defines `I!Op == LAMBDA p1..pm, r1..rp : ebar`.
- Theorems T of N import as `A1bar /\ ... /\ Akbar => Tbar`. [ERRATA] for pp.330-331: with parameters pi, the import must be read `ASSUME NEW p1,...,NEW pm PROVE A1bar /\ ... => Tbar`.
- Why constants cannot get nonconstants: `F == [][c' = c]_c` is valid in N, but `[][x' = x]_x` is not (p.334).

[DERIVED] **UNCERTAIN / delicate:** the parameters pi are declared *constant* for level checking, yet the hiding idiom applies the instance to a *variable* (`Inner(q)`). How strong is an imported theorem `Inner(q)!Thm`?
- If pi is substituted only for VARIABLES of N: Thm is valid in N for q a variable, hence by capture-avoiding substitution for every state function. Import at STATE strength is semantically sound.
- If pi is substituted (also) for a CONSTANT of N, the theorem holds only for constant-level arguments.
The errata's `ASSUME NEW p1,...` (NEW = CONSTANT) is the weak reading: by G2 p.5, a theorem containing nonconstant expressions and declared with CONSTANT parameters may be instantiated only by constants. How SANY/tlapm level-check this was not examined here.

### 3.2 Substitution and implicit binding (SS §17.8, p.334-338) - critical
Principle: "substitution preserves validity; substituting in a valid formula yields a valid formula" (p.334).

ENABLED example (p.335): N has variables x, y; `F == ENABLED (x' = 0 /\ y' = 1)` (valid). With `x <- z, y <- z`, naive substitution gives `ENABLED (z' = 0 /\ z' = 1)`, which is FALSE. "the primed variables in A are really bound identifiers".

Definition of `ebar` (p.337-338, "complete statement of the rules"):
1. Replace every `F -+-> G` with (17.8).
2. Recursively, innermost first, for each declared variable x of N:
   - in each `ENABLED A`, replace each **primed occurrence of x in A** by a new symbol `$x`, different from any identifier or symbol in A;
   - in each `B \cdot C`, replace each primed occurrence of x in B and each unprimed occurrence of x in C by a new `$x`.
3. Replace each qi with ei.

[ERRATA] (pp.337-338, Yuan Yu): *before* step 2, expand inside A, B, C: `UNCHANGED v -> v' = v`; `[e]_v -> e \/ (v' = v)`; `<<e>>_v -> e /\ (v' # v)`. Otherwise the hidden primed occurrences are missed. (And WF/SF must be unfolded since they are defined with ENABLED.)

- Instantiation **distributes** over all constant operators, incl. `\E`, and over "most of the nonconstant operators of TLA+, like priming and []". It does **not** distribute over ENABLED "or any operator defined in terms of ENABLED - in particular, the built-in operators WF and SF", nor `\cdot`, `-+->` (p.337).
- `\EE`/`\AA` bind identifiers *explicitly*: ordinary alpha conversion is required so that no variable in ei is captured. SS does not mention `\EE` in the distribution discussion ("There are two other TLA+ operators that implicitly bind identifiers": `\cdot` and `-+->`); [DERIVED] it distributes modulo alpha conversion, like `\E` (fn 9).
- [ERRATA] Section 17.4: "The rules for defining the meaning of a lambda expression do not prevent 'variable capture' in all cases. A more sophisticated definition is needed" (Gonthier 2007).

**Beta reduction is not INSTANCE substitution** (p.336): N with variables u, v; `A == (u'=u) /\ (v' # v)`, `B(d) == ENABLED d`, `C == B(A)`; `I == INSTANCE N WITH u <- x, v <- x` gives `I!C == ENABLED (($u' = x) /\ ($v' # x))` = TRUE, but `I!B(I!A)` = FALSE. Also `I!H` differs from `(x'=x) /\ I!G(x, x' # x)`. Thus applying an operator with parameter v to expression e puts e' *inside* ENABLED literally: e.g. `F(v) == ENABLED (v' = 0 /\ y' = 1)`, `F(y)` is `ENABLED (y'=0 /\ y'=1)` = FALSE.

SS §8.9.4 (p.114-115) practical version: overbar distributes over /\, [], [..]_v, tuples, \A; "we cannot automatically move the overbar inside the WF because substitution does not, in general, distribute over ENABLED". Although it "does give the right result" in practice, the safe way: expand `WF_v(A) == []<>~ENABLED <<A>>_v \/ []<><<A>>_v`, compute ENABLED "by hand" in the *inner* module, then substitute. Rules given for computing ENABLED (p.115):
1. `ENABLED (A \/ B) == (ENABLED A) \/ (ENABLED B)`;
2. `ENABLED (P /\ A) == P /\ ENABLED A`, P state predicate;
3. `ENABLED (A /\ B) == ENABLED A /\ ENABLED B` if no variable appears primed in both;
4. `ENABLED (x' = exp) == TRUE`, `ENABLED (x' \in exp) == (exp # {})`, x variable, exp state function.
   Rules 3-4 require x to be a *variable*, never a state function/parameter. "it suffices to consider only states satisfying the safety part".

---
## 4. Deduction rules

### 4.1 What SS says [BOOK]
**Refinement, SS §5.8 (p.62-63).** To prove `Spec => \EE mem, ctl, buf : LM!Inner(mem,ctl,buf)!ISpec`:
> "The rules of logic tell us that to prove such a theorem, we must find 'witnesses' for the quantified variables mem, ctl, and buf. These witnesses are **state functions (ordinary expressions with no primes)**, which I'll call omem, octl, and obuf, that satisfy (5.2) Spec => LM!Inner(omem, octl, obuf)!ISpec."

"The tuple <<omem, octl, obuf>> of witness functions is called a *refinement mapping*". Overbar notation: `Fbar == LM!Inner(omem,octl,obuf)!F`. Then (5.3) is proved by an invariant Inv of Spec with `Init => IInitbar` and `Inv /\ Next => INextbar \/ UNCHANGED <<memInt, membar, ctlbar, bufbar>>` (step simulation). The invariance of Inv and any liveness conjunct are separate obligations.

Same pattern SS p.228: `AB(h) == INSTANCE ABCorrectness`, `THEOREM ABSpec => \EE h : AB(h)!ABCSpec`; with TLC, define a state function oh and check `ABCSpecBar == AB(oh)!ABCSpec`, (14.2). "TLC does not handle the hiding operator \EE" (p.221).

Note that `AB(oh)!ABCSpec` is an application of the operator `AB!ABCSpec == LAMBDA h : (capture-avoiding instance)`: primed inner variable under ENABLED is already `$h`, so the result is the *correct* capture-avoiding substitution.

SS nowhere says when a refinement mapping exists (that is Abadi-Lamport/auxiliary variables), nor states an elimination rule.

**Equivalences, SS §10.6.2 (p.154-155):**
- (Scope) If h doesn't occur in S1: `(\EE h : S1 /\ S2) <=> S1 /\ (\EE h : S2)`.
- (Split) If S1 mentions only h.c1 and S2 only h.c2: `(\EE h : S1 /\ S2) <=> (\EE h1 : T1) /\ (\EE h2 : T2)`, Ti obtained by substituting variable hi for expression h.ci.
- **Compositional Hiding Rule** (verbatim): "If the variable h does not occur in the formula Ti, and Si is obtained from Ti by substituting h[i] for q, then `(\EE h : \A i \in C : Si) <=> (\A i \in C : \EE q : Ti)` for any **finite** set C." Footnote 6: "not true in general if C is an infinite set; but the examples in which it doesn't hold are pathological". Also `(\EE h : []IsFcnOn(h, C) /\ \A i \in C : Si) <=> (\A i \in C : \EE q : Ti)`.
  Side conditions: C finite (and constant); h occurs in Si only as h[i]; [DERIVED] "substituting h[i] for q" must be the capture-avoiding instantiation when Ti has WF/SF.
- **Warning:** for infinite C, `\EE` does not commute with `\A` the Skolem way. Do not implement a Skolemization rule `(\A c : \EE x : F) => \EE f : \A c : F(f[c])`.

**Interface refinement, §10.8 (p.158-165):** `LSpec == \EE h : IR /\ HSpec` (10.9). IR should ideally satisfy "the formula \EE h : IR should be valid". Data refinement: IR = `[]P`, P defining h as a function of l: e.g. `[](h = HourVal(b))`. [DERIVED] by E1 with witness f, `\EE h : [](h = f)` is valid, if h not in f, and `(\EE h : [](h = f) /\ H(h)) <=> H(f)`. The <= is E1; => needs `[](h=f) => (H(h) <=> H(f))`, which holds semantically for capture-avoiding substitution (ENABLED subformulas included), but NOT for naive H(f).

**Other uses:** RTBound in RealTime (p.123, 125): `\EE t : Timer(t) /\ MaxTime(t) /\ MinTime(t)`: `\EE` over a LET operator with parameters (not INSTANCE). Present in tlapm at `/home/user/tlapm/library/RealTime.tla:15`. Here `ENABLED <<A>>_v` does not contain t, so the naive substitution is harmless there.

**Temporal rules (SS §8.2-8.3, p.92-95; G2 §8.3):** Modus ponens; Generalization ("From F we can infer []F"); Implies Generalization ("From F => G infer []F => []G"). A *rule* is not a tautology: F => []F is not valid. Axioms for "any temporal tautology that [...] contains no quantifiers" are said to exist (p.92); nothing on quantifiers.

### 4.2 E1/E2 as in the TLA paper (context; tla-actions Fig. 9)
```
E1. F(f/x) => \EE x : F            x a variable, f a state function
E2. F => G                         x does not occur free in G
    ------------------
    (\EE x : F) => G
```
(E2's premise is *validity* of F => G.) Dual forms [DERIVED]: `(\AA x : F) => F(f/x)`; from `G => F`, x not free in G, infer `G => \AA x : F`.

[DERIVED] Soundness of E1 w.r.t. the corrected semantics. Given `s |= F(f/x)`, let t[n] = s[n] with x set to s[n][[f]]. Then s, t agree after erasing x so `s ~x t`, and `t |= F` by the substitution lemma. The lemma needs: f of level <= 1 (value depends on one state); F's substitution capture-avoiding for explicit binders and for ENABLED, `\cdot`, `-+->` as in 3.2. No restriction on f mentioning x itself (value of old x is used), except scoping rules of TLA+.

[DERIVED] Soundness of E2: if `s ~x t` and `t |= F`, then `t |= G`, and then `s |= G` because x is not free in G *and G is stuttering invariant*.

### 4.3 G2's rule (G2 p.36, verbatim) and its unsoundness for non-INSTANCE operators
> "We plan eventually to add a back-end prover that can handle temporal formulas with constant quantification - that is, ones with the operators \A and \E. We would also like to add a way for TLAPS to apply the rule
> `THEOREM ASSUME NEW TEMPORAL F(_), NEW STATE e  PROVE F(e) => \EE x : F(x)`
> that justifies proofs by refinement mappings. **There is little incentive to implement more general reasoning about temporal quantification.**"

[DERIVED] Counterexample if F may be any (temporal-level) operator, applied by ordinary beta reduction:
```
VARIABLE y
F(v) == ~ ENABLED (v' = 0 /\ y' = 1)       \* level-correct (p.324), state-level, hence temporal
```
- `F(y)` is `~ENABLED (y' = 0 /\ y' = 1)` = TRUE.
- `\EE x : F(x)` is `\EE x : ~ENABLED (x' = 0 /\ y' = 1)` = FALSE (x and y distinct variables).
So `F(y) => \EE x : F(x)` is FALSE. Under G2 p.5 ("These theorems assert a rule that is valid whenever expressions or operators of the specified (or lower) level are substituted for the declared identifiers") the rule as stated is thus invalid. Fairness variant, without explicit ENABLED:
```
F(v) == [][FALSE]_y /\ WF_y(v' = v /\ y' # y)
```
Naively, `F(y)` has the action `y' = y /\ y' # y`, never enabled, so its WF is TRUE and `F(y) <=> [][FALSE]_y`, satisfied by any behavior with constant y. But with x distinct from y the action `x' = x /\ y' # y` is always enabled, so WF requires infinitely many changes of y, contradicting `[][FALSE]_y`: `\EE x : F(x)` is FALSE. The naive rule would "prove" `~[][FALSE]_y`, a non-theorem. So realistic fairness specs are affected.

G2 §5.2 (p.7-8) could be invoked to rescue it: "TLA+2 allows instantiation of an operator parameter only by a Leibniz operator". But that would forbid all useful F: "The only built-in TLA+ operators that are not Leibniz are the action operators and the temporal operators". `LAMBDA x : Init(x) /\ [][Next(x)]_x` is non-Leibniz. So the Leibniz condition is not the right side condition.

Correct side conditions - any one of these [DERIVED]:
- (i) the body is `\EE x : B` and the premise is *computed by the prover* as B with e capture-avoidingly substituted for x (3.2, incl. errata expansions);
- (ii) x (the LAMBDA/operator parameter) does not occur, after full expansion, primed inside an `ENABLED` (incl. WF/SF, and via `UNCHANGED`, `[.]_v`, `<<.>>_v`), nor under `\cdot`/`-+->`;
- (iii) all such occurrences come via a non-inlined INSTANCE operator (`Inner(e)!Spec`), whose body already uses `$x`.
What must be rejected: matching the goal `\EE x : F(x)` syntactically against fact `F(e)` after beta-reducing both naively. **Order of definition expansion matters:** `Inner(q)!Spec` expanded with q first seen as variable, then substituted naively, would lose the `$`-renaming.

### 4.4 Rules with a context (what a TLAPS step needs) [DERIVED]
Sequent H |- G means: for each behavior, H implies G.
- **Intro:** from `H |- B[e/x]` infer `H |- \EE x : B`. No condition on H (it is E1 + modus ponens). e level <= 1.
- **Elim:** from `H |- \EE x : B` and `H, B |- G` with x a fresh *VARIABLE*, infer `H |- G`, provided x is not free in H, G **and H, G are stuttering invariant** (contain no level-2 formula). H need not consist of box formulas.
  Facts in H used only as *valid* theorems may be action-level: `|= A` for an action A is legitimate since validity quantifies over all behaviors. The restriction is on *local assumptions* and the goal.
- After Elim, B is an ordinary assumption: box formula only if B is; so generalized necessitation (4.6) applies as usual.

### 4.5 Counterexample when context/goal is action-level [DERIVED]
In a proof, `y' # y` may be an assumption or goal. Take
```
B == (x = 0) /\ [][ x' = 1 /\ (x = 0 => y' = y) ]_<<x,y>>
```
`\EE x : B` is **valid**: insert a step that sets x from 0 to 1 with y unchanged, then let y follow s. But `B /\ (y' # y)` is unsatisfiable under the first-two-states reading: a first step that changes y from x = 0 is neither allowed by the bracketed action nor a stuttering step. So unrestricted Elim would prove `ASSUME y' # y PROVE FALSE`, i.e. `y' = y` for a declared variable: contradiction with the logic. Similarly with goal `y' = y`. The same applies to conversions through tlapm steps with action-level statements. State-level hypotheses are safe (first state).

### 4.6 Boxes and necessitation
[BOOK, G2 p.36] F is a *box formula* iff `THEOREM F <=> []F`. `[]F`, `<>[]F`, `[]F \/ []G`, constants are; hence WF, SF. **Generalized Necessitation Rule: "A proof of a formula F using only assumptions that are [] formulas proves []F."**

[DERIVED, by the suffix/prefix property 2.3(c)]
- If F is a box formula, so are `\EE x : F` and `\AA x : F`.
- `\AA x : []F <=> [] \AA x : F`; `\EE x : <>F <=> <> \EE x : F`.
- `(\EE x : []F) => [] \EE x : F` valid; the **converse is not**: `F == (x = TRUE) /\ <>(x = FALSE)`.
- `\EE x : (F \/ G)` distributes; `\EE x : (F /\ G) => (\EE x:F) /\ (\EE x:G)` only.
- `\EE x : F <=> F` if x not free in F and F stuttering invariant.

### 4.7 Relation between rigid and flexible quantifiers
- [BOOK, SS p.109-110] `\E r : [](x = r)` says x never changes. [DERIVED] A state-function witness for `\E r` is unsound: `[](x = x)` would prove `\E r : [](x = r)`. Conversely, `(\E r : F(r)) => \EE x : F(x)` is valid (constant witness; capture caveat of 4.3), the converse not.
- tla-actions Note 16 (p.49): `\E c : F == \EE x : F(x/c) /\ [][FALSE]_x`.
- Eliminating `\EE x` by a NEW CONSTANT would let one prove `[](x' = x)`-style facts, unsound; a NEW STATE symbol is not independent of the variables under ENABLED (6.1).

---
## 5. SS on machine closure and related

### 5.1 Definition, SS §8.9.2 (p.111-113) [BOOK]
> "Let a *finite behavior* be a finite sequence of states. We say that a finite behavior s satisfies a safety property S iff the behavior obtained by adding infinitely many stuttering steps to the end of s satisfies S. If S is a safety property, then we define the pair of formulas S, L to be *machine closed* iff every finite behavior that satisfies S can be extended to an infinite behavior that satisfies S /\ L. We call (8.39) machine closed if the pair of formulas Init /\ [][Next]_vars, Liveness is machine closed."

- Subaction: "A is a subaction of Next iff A implies Next". Weaker (fn 6): "for every state s of every behavior satisfying (8.38), if A is enabled in state s then Next /\ A is also enabled in s".
- Theorem (stated without proof): (8.39) is "guaranteed to be machine closed if Liveness is the conjunction of weak and/or strong fairness properties for subactions of Next". Fn 8 precise: "for a **finite or countably infinite** conjunction of properties of the form WF_v(A) and/or SF_v(A), where each <<A>>_v is a subaction of Next. This result also holds for the weaker definition".
- Non-example (8.40): `(x=0) /\ [][x'=x+1]_x /\ WF_x((x>99) /\ (x'=x-1))`.
- §8.9.3 (p.113-114): "Machine closure is a property of a pair of formulas, not of a system". Possibility: S, []<><<A>>_v machine closed = always possible for infinitely many <<A>>_v actions. This can be proved by "conjoining suitable fairness conditions on the input actions" and showing they imply the desired property.
- §8.9.5 "The Unimportance of Liveness" (p.116): most benefits come from the safety part. §8.9.6: most general recommended spec form (8.42) `\EE v1..vn : Init /\ [][Next]_vars /\ Liveness`.
- §10.6.1 (p.152-154): conjunction of machine-closed components need not be machine closed; interleaving compositions with fairness on subactions are. Counterexample `HC /\ RTBound(hr'=hr-1,hr,0,3600) /\ RTnow(hr)` (Zeno); RTBound contains a hidden timer.
- TLC consequence p.230: cannot check that a non-machine-closed spec satisfies a safety property.

### 5.2 Internalizing machine closure [DERIVED, **UNCERTAIN** - cross-check with open-systems/conjoining notes]
Inspired by (17.8). With **x** the tuple of all variables of F and hat, b fresh:
```
Cl(F) == \AA b : ( (b \in BOOLEAN) /\ [][b' = FALSE]_b /\ <>~b )
                 => \EE ^x : ^F /\ [](b => (x = ^x))
```
should say "every finite prefix (up to stuttering) extends to a behavior satisfying F", so machine closure of (S, L) is validity of `S => Cl(S /\ L)`. For Spec with only fairness of subactions, a proof via Intro needs a *witness for ^x after b becomes false*, i.e. a generated behavior: not a state function of the current state. E1/E2 alone cannot produce it; one needs an additional principle constructing behaviors (recursion/dependent choice, e.g. `(\EE x : Init /\ [][N]_x /\ fairness)` from `\E x : Init` and enabledness). SS gives **no** such rule.

---
## 6. G2 on proofs and temporal reasoning

### 6.1 Declarations in ASSUME (G2 §4.2, p.4-6) [BOOK]
- Forms: `[NEW] CONSTANT | STATE | ACTION | TEMPORAL id` or `id(_,...)`; `NEW`/`CONSTANT id \in S`; `[NEW] VARIABLE id` (identifier only: no arity, no `\in`). "The declaration NEW is equivalent to CONSTANT."
- Meaning: a theorem "assert[s] a rule that is valid whenever expressions or operators of the specified (or lower) level are substituted for the declared identifiers". "If **all** the expressions and identifiers that appear in a theorem have constant level, then the theorem is valid when expressions of any level are substituted".
- "You can also use a VARIABLE declaration in an ASSUME to state that some identifier is a TLA+ variable." Example valid: `ASSUME VARIABLE x, VARIABLE y PROVE ENABLED x' # y'`. "The theorem would not be valid if 'VARIABLE' were replaced by 'STATE' because the resulting theorem would allow any state-level expressions to be substituted for x and y. Substituting the variable z for both x and y would then yield the conclusion ENABLED z' # z'".
- => VARIABLE is the only declaration that gives independence of x' under ENABLED; it is the correct one for the eigenvariable of `\EE` Elim / `\AA` Intro. [DERIVED] Conversely a theorem with NEW VARIABLE must be instantiated only by *distinct variables* (or by capture-avoiding substitution), not by naive replacement with state functions. G2 does not state that instantiation rule: gap.

### 6.2 Meaning of ASSUME/PROVE
- §8.2 (p.34): `ASSUME A1, NEW x \in S, A2 PROVE B` "asserts the formula `\A x : A1 /\ (x \in S) /\ A2 => B` except that x cannot be a free identifier in A1". Operators: outermost second-order `\A` only (p.34-35). "TLA+ remains essentially in the realm of first-order (temporal) logic".
- §8.3 (p.35): "for a temporal formula F, the statement THEOREM F asserts that F is true on all behaviors". `ASSUME F PROVE []F` "is equivalent to THEOREM F => []F", **not** the necessitation rule. So assumptions are *local* (per-behavior), consistent with H |- G in 4.4.
- No quantifier is given for NEW VARIABLE. [DERIVED] It must be `\AA`: `ASSUME NEW VARIABLE x, F PROVE G` == `\AA x : F => G` (when F, G are stuttering invariant). By `\AA`/E2, if x not free in G this gives `(\EE x : F) => G`.
- §4.2 end: "The meaning of ASSUME/PROVE assertions is subtle when they contain temporal or action-level formulas."; §8.3 discusses temporal only; the *action-level* case (local assumption read on the first step) is not defined in G2: gap.

### 6.3 Temporal steps (§8.3, §7.8)
- Necessitation (THEOREM F gives THEOREM []F). "We would like to use the Necessitation Rule inside a proof, to deduce []F from a proof step that asserts F. However, that's not sound" (example with Init in the assumptions). Then the generalized rule (4.6). ASSUME statements of modules are constant so box.
- §7.8 (p.33): "TLAPS can perform only propositional temporal-logic reasoning, meaning it can't prove formulas that involve quantification over temporal formulas. We expect that a complete implementation will require **no changes to anything described in this document**." PTL uses the Generalized Necessitation Rule (p.36).

### 6.4 Proof steps; relation to \EE, \AA (§7.4-7.5)
G2 **never** mentions `\EE`/`\AA` in connection with PICK, WITNESS, TAKE, HAVE, SUFFICES; the only occurrence of `\EE` is the rule on p.36. No level restrictions are given on any of these steps.

| Step | G2 definition | For temporal quantifiers |
|---|---|---|
| `SUFFICES A` (p.25) | proof shows current goal from A; afterwards A's declarations/assumptions added, PROVE is the goal | `SUFFICES ASSUME NEW VARIABLE x, F PROVE G` is syntactically available; adequate vehicle for Elim |
| `PICK x \in S : P` (p.25-26) | `\E x \in S : P`, then `SUFFICES ASSUME NEW x \in S, P PROVE G`; declares **constants** | only `\E`. A PICK for `\EE` would need NEW VARIABLE + the checks of 4.4 |
| `TAKE t` (p.28) | goal must be obviously equivalent to `\A t : G`; `SUFFICES ASSUME NEW CONSTANT x ... PROVE G` | only `\A`; for `\AA` needs NEW VARIABLE |
| `WITNESS e` (p.29-30) | goal obviously equivalent to `\E id.. : G`; becomes `SUFFICES Gbar`, "the formula obtained by substituting each e_j for id_j in G", proof OBVIOUS | only `\E`. For `\EE`: e level <= 1 and capture-avoiding substitution. For `\E` with temporal body e must be *constant* level (4.7); G2 does not say so: gap |
| `HAVE F` (p.27) | goal `H => G`; `SUFFICES ASSUME F PROVE G` | valid locally for temporal formulas |
| `CASE F` (p.24) | `ASSUME F PROVE G` | same |
| `INSTANCE` theorems (p.19, 32-33) | `Mod!Thm` is `ASSUME Abar PROVE Tbar`; proofs must discharge Abar | see 3.1 |

Also [BOOK p.29-30]: naming `sigma!(e)` selects a bound-body with e substituted (p.13-14): for `\EE x : F` a subexpression name `D!(e)` is a naive-looking substitution. UNCERTAIN whether G2 intends it for `\EE` ("any construct that introduces bound identifiers"); it is another potential capture path.

### 6.5 Leibniz operators (G2 §5.2, p.7-8)
Theorem `(C = D) => (F(C) = F(D))` in a constant module must not be instantiated with F <- Prime: only Leibniz operators may instantiate operator parameters. "For a defined operator to be non-Leibniz, one of its parameters must appear in the definition within an argument of a non-Leibniz operator like '." Consequence [DERIVED]: from `x = y` (first state only) nothing follows about `\EE z : F(x,z)` vs `\EE z : F(y,z)`: `\EE` is a non-Leibniz temporal operator and must be opaque (not congruence-closed) to first-order backends; also `[](x = y)` allows replacement only modulo ENABLED capture.

---
## 7. Is the source theory sufficient? Gaps
1. Semantics: sufficient **only with the 2016 erratum**.
2. Rules: SS has no Elim rule; use tla-actions E1/E2.
3. Context version of E2, and the ban on level-2 local assumptions/goals: absent from both sources (4.4-4.5).
4. Capture under ENABLED for E1: SS gives the mechanism for INSTANCE, G2's formulation of the rule ignores it (4.3).
5. Imported theorems through parametrized instances (`Inner(q)!Thm`), needed after Elim to reuse invariants of the inner spec with q a VARIABLE: SS omitted parameters altogether; the erratum gives NEW (= constant) parameters, too weak to use with a flexible q. A STATE/VARIABLE-level import is needed for usability; soundness argument in 3.1, UNCERTAIN on how level checks in SANY/tlapm treat it.
6. History/prophecy/stuttering variables: E1/E2 with state-function witnesses do not yield `Spec => \EE h : SpecH`; not discussed in SS/G2 (only "\EE h : IR should be valid", p.164). See auxiliary-variables notes.
7. Machine closure: only semantic statement and an unproved theorem; no deductive rule.

## 8. Suggested soundness regression tests (all must FAIL to prove) [DERIVED]
1. `~ENABLED(y'=0 /\ y'=1) => \EE x : ~ENABLED(x'=0 /\ y'=1)` using witness y through an operator F(_) or LAMBDA; and the WF/SF variants, incl. `UNCHANGED <<x,y>>`, `<<A>>_<<x,y>>`.
2. `ASSUME y' # y, \EE x : B PROVE FALSE` with B of 4.5; and goal `y' = y`.
3. `(\EE x : (x = 0) /\ <>(x = 1)) => FALSE` through a constant/rigid Skolem symbol.
4. `(\EE x : x = y /\ [](x = 0)) => [](y = 0)`; `(\EE x : [](x \in y)) => \E c : [](c \in y)`.
5. `[](\EE x : F) => \EE x : []F` for `F == x = TRUE /\ <>(x = FALSE)`.
6. Witness of level 2 (`y'`) or 3; body of level 2 (`\EE x : x' = y`) must be rejected.
7. Capture by an explicit binder: `\EE x : \AA y : [](x = y)` is FALSE, but the capturing instance x <- y gives `\AA y : [](y = y)` = TRUE, so witness y must be alpha-renamed; elimination with x occurring in goal/context, incl. hidden inside unexpanded definitions, INSTANCE, or step names.
8. `\E c : [](x = c)` with WITNESS x.
9. Generalized necessitation after Elim of a non-box body: `\EE x : (x = y) /\ (y = 0)` must not give `[](y = 0)`.
Must be provable (semantic sanity, distinguishes the errata semantics): `\EE x : [](x = 0)`; `\EE x : (x = y) /\ [][x' = y']_<<x,y>>`.
Valid but not provable with state-function witnesses alone: `\EE x : (x = 0) /\ <>(x = 1)`.
