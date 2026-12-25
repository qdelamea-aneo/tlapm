# T5 — Closure, machine closure, `-+->`, and what `\EE` must provide to prove them

Conventions. `[SOURCE]` = stated in a cited document. `[DERIVED]` = my own derivation, with proof or argument given here; not found in a source.
`[CHECKED]` = checked by tlapm or TLC on the files in `/home/user/ee-work/notes/T5-examples/`. `UNCERTAIN` = not settled.
Page numbers are the printed ones; "pdf p." is the PDF page.

Abbreviations: CS = Conjoining Specifications (TOPLAS 17(3), 1995); OS = Open Systems in TLA; SS = Specifying Systems;
ERM = Existence of Refinement Mappings; AV = Auxiliary Variables in TLA+; PMS = Prophecy Made Simple; TLA = The Temporal Logic of Actions.
Three more documents, not in the bibliography, were fetched from lamport.azurewebsites.net because they carry the key statements:
PPP = Proving Possibility Properties (`/pubs/lamport-possibility.pdf`); OFR = An Old-Fashioned Recipe for Real Time (`/pubs/lamport-old-fashioned.pdf`);
SCP = A Science of Concurrent Programs (`/tla/science.pdf`).

## 0. Bottom line

1. No source consulted gives the explicit TLA formula for `C(F)` or `-+->`. CS, OS, PPP and OFR only *claim* expressibility and define both semantically. Section 2 gives formulas I derived.
2. The only explicit `\EE` formulation found is Merz's (Google Group, Oct 2026). **As literally written it does not define closure** (counterexample in 3.2). A corrected version is given, and a much simpler "cut variable" formulation (2.1) that suits a prover.
3. For `(Init /\ [][Next]_v, fairness)` the witness for `\EE y` is **not** a state function of the existing variables. It needs (a) a history-determined variable, and (b) an ever-ticking "clock" variable, because the witness must keep moving after the original variable has stopped forever. No insertion of extra stuttering states is needed semantically. No prophecy variable is needed.
4. Everything except the quantifier steps is ordinary TLAPS work. For the counter example the `\EE`-free core is proved by the released tlapm, 21/21 obligations `[CHECKED]`; dropping the clock, dropping `<>~b`, or corrupting the recursion each makes it fail `[CHECKED]`. The `\EE` wrapper itself has NOT been checked by any tool.
5. Minimal primitive rules: EE-intro (state function), EE-elim, HIST (history-determined variable), CLOCK (infinite stuttering variable), and `\AA`-intro/elim (dual of EE). Side conditions in section 5.

## 1. Definitions and propositions `[SOURCE]`

### 1.1 Finite behaviors, safety, closure

- CS §3.4.1 p.518 (identical in OS §2.4 p.6): "A finite sequence of states is called a finite behavior. For any formula F and finite behavior rho, we say that rho *satisfies* F iff rho can be extended to an infinite behavior that satisfies F. For convenience, we say that the empty sequence <> satisfies every formula (even false)." (The last sentence is CS only.)
- "A *safety property* is a formula that is satisfied by an infinite behavior sigma iff it is satisfied by every prefix of sigma [Alpern and Schneider 1985]. For any predicate Init, action N, and state function v, the formula Init /\ [][N]_v is a safety property. **It can be shown that, for any TLA formula F, there is a TLA formula C(F)**, called the closure of F, such that a behavior sigma satisfies C(F) iff every prefix of sigma satisfies F. Formula C(F) is the strongest safety property such that |= F => C(F)."
- PPP eq. (1), pp.2-3, the cleanest definition (rho ranges over *nonempty* finite prefixes):

      [[C(Pi)]](sigma)  ==  \A rho [prefix of] sigma : \E tau \in S^inf : [[Pi]](rho . tau)

  PPP Prop. 1 (p.3): (1) |= Pi => C(Pi); (2) |= Pi => Phi implies |= C(Pi) => C(Phi).
  PPP p.5: "Using \EE, we can express P_Pi(P) and C(Pi) as TLA formulas, for any formulas Pi and P. Propositions 1 and 2 can then be proved by temporal-logic reasoning." No formula is given.
- SS §8.9.2 p.112 uses another definition: a finite behavior satisfies a *safety* property S iff adding infinitely many stuttering steps at its end satisfies S. OFR footnote 1 (p.1549) notes that the two lead to the same definition of a safety property, because of stuttering invariance. They are not interchangeable for a non-safety F.
- ERM §2.1 (p.7): topological version. sigma is a limit point of S iff some sequence of elements of S converges to it; closure = set of limit points. A safety property is a closed set.

Empty-prefix discrepancy (matters only for unsatisfiable formulas): CS says the empty prefix satisfies every formula. SS §16.2.4 p.315 says "H is true of the empty prefix iff H satisfies some behavior".

### 1.2 Machine closure

- CS §3.4.2 p.519: "A pair of properties (P, L) is called *machine closed* iff C(P /\ L) equals P [Abadi and Lamport 1991]."
- SS p.112: "If S is a safety property, then we define the pair of formulas S, L to be machine closed iff every finite behavior that satisfies S can be extended to an infinite behavior that satisfies S /\ L."
- OFR p.1550, two equivalent forms: "(i) C(Pi /\ L) equals Pi, or (ii) for any safety property Psi, if Pi /\ L implies Psi then Pi implies Psi."
- SCP §4.2.2.2, Theorem 4.5 (p.93, proof App. B.4 pp.290-291): "If S is a safety property and L a liveness property, then <S, L> is machine closed iff |= C(S /\ L) <=> S".
- Direction that carries content: C(S /\ L) => S is automatic when S is a safety property (monotonicity plus S = C(S); SCP B.4 step 1.1). **One only has to prove S => C(S /\ L).** If S is not a safety property, that implication alone is not "machine closed" in the CS sense.
- SS p.114: "Machine closure is a property of a pair of formulas, not of a system." The pair must be explicit in any statement. Merz made this correction in the thread.

### 1.3 Subactions

Three non-equivalent definitions circulate:

| Source | A is a subaction iff |
|---|---|
| SS p.111; SCP §4.2.7 p.107 | \|= A => Next |
| SS p.111 footnote 6 | for every state s of every behavior satisfying Init /\ [][Next]_vars: ENABLED A in s implies ENABLED (Next /\ A) in s |
| CS §3.4.2 p.519; OFR p.1550 | for every finite rho = r_0..r_n satisfying P with A enabled in r_n, there is r_{n+1} such that r_0..r_{n+1} satisfies P and <r_n, r_{n+1}> is an A step |

OFR p.1550 gives the exact condition as a formula: A is a subaction of Init /\ [][N]_v iff `Init /\ [][N]_v => []((ENABLED A) => ENABLED (A /\ [N]_v))`. This is provable with today's ENABLED support, and is the right premise for a rule.
SCP footnote 7 (p.107): the theorems also hold with |= Inv /\ A => Next, Inv an invariant.

### 1.4 Sufficient conditions for machine closure

- **CS Proposition 1** (p.519): "If P is a safety property and L is the conjunction of a countable number of formulas of the form WF_w(A) and/or SF_w(A) such that A /\ (w' # w) is a subaction of P, then (P, L) is machine closed."
- OS Proposition 1 (p.6), stronger hypothesis: A implies N; conclusion C(Init /\ [][N]_v /\ L) = Init /\ [][N]_v.
- SS p.112 and footnote 8: finite or countably infinite conjunction of WF_v(A)/SF_v(A), each <<A>>_v a subaction of Next.
- SCP Theorem 4.7 (p.108): "Let Init be a state predicate, Next an action, and v a tuple of all variables occurring in Init and Next. If A_i is a subaction of Next for all i in a countable set I, then the pair <Init /\ [][Next]_v, \A i \in I : XF_v^i(A_i)> is machine closed." **Side conditions: I countable; v contains all variables.**
- PPP Proposition 3 (p.5), more general: if M => N, and F is a countable conjunction of WF_v(A)/SF_v(A) with each <<A>>_v => M, then C(Init /\ [][N]_v /\ <>[][M]_v /\ F) = Init /\ [][N]_v.
- OFR Proposition 2 (p.1551): "If (Pi, L) is machine closed, x is a tuple of variables that do not occur free in L, and \EE x : Pi is a safety property, then ((\EE x : Pi), L) is machine closed."
- OFR Proposition 3 (p.1551): "If (Pi, L1) is machine closed and Pi /\ L1 implies L2, then (Pi, L2) is machine closed."

Proof of SCP Thm 4.7 (App. B.6 pp.292-293), which any witness must mirror: enumerate I so each i occurs infinitely often. At turn j, if the current prefix can be *extended to a finite behavior satisfying S ending in a state where <<A_f(j-1)>>_v is enabled*, extend it so and take that step; otherwise stutter. The construction uses reachability lookahead, not only current enabledness (needed for SF; see 4.4).

### 1.5 Closure and `\EE`

- CS §B2 p.A-3: "This reasoning can be difficult because C and \EE do not commute."
- CS Lemma 8 (p.A-4): |= C(\EE x : C(M)) = C(\EE x : M).
- CS Proposition 2 (p.519, checked on the page image): let x, x_1..x_n be tuples such that no variable in x_i occurs in M or in any M_j, i # j. If |= /\_i C(M_i) => \EE x : C(M), then |= /\_i C(\EE x_i : M_i) => C(\EE x : M). Same as OS Prop. 2.
- ERM Proposition 2 (p.14): if a safety property P is fin (finitely invisibly nondeterministic) then the externally visible property it induces is a safety property. **Without fin, `\EE x : (Init /\ [][N]_v)` need not be a safety property.** A prover must never assume it is.
- OFR §2.4 (p.1551): if h is history-determined for a safety property Pi, then \EE h : Pi is a safety property.
- Machine closure is not preserved by prophecy variables: AV §4.6 pp.38-39 and PMS §4.3. It is preserved by history variables (SCP §7.2.2 p.173) and stuttering variables (AV §5.5 p.47).

### 1.6 `-+->` ("while-plus") and related operators

- CS §3.5.3 p.520: "E -+-> M is true of a behavior sigma iff E => M is true of sigma and, for every n >= 0, if E holds for the first n states of sigma, then M holds for the first n+1 states of sigma. It follows [...] that E -+-> M equals (C(E) -+-> C(M)) /\ (E => M)."
- SS §16.2.4 p.316 (checked on the page image):

      sigma |= F -+-> G  ==
        LET PrefixSat(n, H) == \E_behavior tau : /\ \A i \in 0..(n-1) : tau[i] = sigma[i]
                                                 /\ tau |= H
        IN  /\ sigma |= F => G
            /\ \A n \in Nat : PrefixSat(n, F) => PrefixSat(n+1, G)

  The two versions differ at n = 0 only: CS always requires M of the first state; SS requires it only if F is satisfiable.
- `E -> M` ("while", CS §3.5.2 p.520): same with "first n states" on both sides; equals (C(E) -> C(M)) /\ (E => M).
- If E is a safety property, E -+-> M equals (M -> E) -> M. If E and M are both safety and v contains all free variables of M, E -+-> M equals E_{+v} -> M. (CS p.520; CS Lemmas 6 and 11.)
- E_{+v} (CS §3.5.1 p.519): sigma satisfies E, or there is n such that E holds for the first n states and v never changes from the (n+1)st state on.
- **CS Proposition 3** (p.520, checked on the page image), the only explicit `\EE` encoding with an auxiliary flag in these papers: x a tuple of variables none of which occurs in v; s not occurring in Init, N, w, v, x;

      IH == (Init /\ (s = 0)) \/ (~Init /\ (s = 1))
      NH == \/ (s = 0) /\ \/ (s' = 0) /\ (N \/ (w' = w))
                          \/ (s' = 1) /\ ~(N \/ (w' = w))
            \/ (s = 1) /\ (s' = 1) /\ (v' = v)
      |= (\EE x : Init /\ [][N]_w)_{+v}  =  \EE x, s : IH /\ [][NH]_<<w,v,s>>

  SCP §8.2 p.259 gives a slightly different encoding (its flag may switch to 1 at any time).
- OS §3 p.7: "The formula E -+-> M can be expressed in terms of the primitives ', [], and \EE." No formula.

Rules without `+` or `C`: CS Prop. 4 (p.521): E, M, R safety, v containing all free variables of M; |= E /\ R => M and |= R => (E _|_ M) imply |= E_{+v} /\ R => M.

## 2. Explicit formulas `[DERIVED]`

Notation: x is the tuple of **all** free (flexible) variables of F; F(y) is F with y for x; b, c, y are fresh.

### 2.1 Closure with a cut variable

    Cut(b)  ==  b = TRUE /\ [][b = TRUE /\ b' = FALSE]_b /\ <>(b = FALSE)
    CL_F(x) ==  \AA b : Cut(b) => \EE y : F(y) /\ [](b => (y = x))

Claim: sigma |= CL_F iff every nonempty finite prefix of sigma extends to a behavior satisfying F.

- (=>) Given a prefix of length n >= 1, set b TRUE on states 0..n-1 and FALSE afterwards; Cut(b) holds. The `\EE` gives a behavior satisfying F(y) whose states while b holds are, up to stuttering, the prefix. F(y) depends on y only and is stuttering invariant, so the prefix itself extends to a behavior satisfying F.
- (<=) Let tau be sigma with stuttering and arbitrary b satisfying Cut(b). The b-part is a finite nonempty stuttered prefix; by hypothesis it extends to a behavior of F; take y along that extension, pointwise.

Conditions, each necessary:
- `<>(b = FALSE)` is required. Without it b may stay TRUE and the formula demands F of x itself, i.e. CL_F would be equivalent to F.
- All free variables of F must be copied. If z is free in F and not copied, the extension would have to use the *actual* future of z; that is not closure.
- x = y must be demanded only while b holds, including the last TRUE state.

Machine closure of (S, L), for S a safety property:

    MC(S, L)  ==  S(x) => \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => (y = x))        must be VALID.

### 2.2 `-+->`

With c the "one state longer" marker:

    Cut2(b,c) == /\ b = TRUE /\ c = TRUE
                 /\ [][b = TRUE /\ b' = FALSE]_b
                 /\ [][c' = b]_<<x,b,c>>
                 /\ <>(c = FALSE)
    Pre(H,b)  == \EE y : H(y) /\ [](b => (y = x))
    E -+-> M  ==  /\ E(x) => M(x)
                  /\ \EE y : M(y) /\ (y = x)                       \* n = 0, CS version
                  /\ \AA b,c : Cut2(b,c) /\ Pre(E,b) => Pre(M,c)   \* n >= 1

(SS version of the n = 0 conjunct: guard it by `\EE y : E(y)`.) While b is TRUE, c stays TRUE; on the step where b falls c' = TRUE; on the next changing step c falls. So c covers exactly the b-prefix, the following state, and stutters of it. UNCERTAIN: argued by hand only; test before relying on it. `-+->` is not needed for machine closure.

## 3. Google Group

Texts are saved in `/home/user/ee-work/notes/google-group/`. The page chrome was stripped; message bodies are untouched.

### 3.1 "Checking or proving machine closure of a temporal formula" (`machine-closure-thread.txt`, https://groups.google.com/g/tlaplus/c/0WYLPUKzHw0)

Helwer, Oct 17 2026, asks how to: "1. State "formula F is machine-closed" as a proposition in TLA 2. Write a proof of that theorem using functionality available in TLAPS 3. Alternatively, model-check that F is machine closed over a finite model".

Merz, Oct 17 2026, exact formulas:

    H(x,h) == h = << x >> /\ [][x' # x /\ h' = Append(h,x')]_<<x,h>>

    "Note that both of the following are valid:"
    \AA x : \EE h : H(x,h)
    F(x) <=> \EE h : F(x) /\ H(x,h)

    CF(x) == \EE hx :
       /\ H(x, hx)       \* record the values of x as hx
       /\ [](LET n == Len(hx)  \* fix the current length of the history
             IN  \EE y, hy :  \* find a new sequence y and history hy such that
                 /\ F(y) /\ H(y,hy)   \* y satisfies F and agrees with x on all values up to step n
                 /\ [](\A i \in 1 .. Min(n, Len(hy)) : hy[i] = hx[i]))

"Because no tool supports reasoning about \EE and \AA, I don't see how to mechanically check machine closure of a formula."
He calls the formulas "not really satisfactory" because they only "mirror the semantic definitions of machine closure".

Helwer, Oct 19: asks "What is a good resource for proof rules for \EE and \AA statements? Like given a proposition which uses \EE or \AA, what suffices as proof of that proposition?" and points to PPP.

Merz, Oct 26 2026: "first of all, the second part of my answer to your original question was really nonsense. When we talk about machine closed specs, we need a pair (S,L) [...] The pair is machine closed if S(x) \equiv CF(x) where CF(x) is the formula defined in the first part of my answer, but with S /\ L substituted for F."

    (\EE-intro)  F(exp) => \EE x : F(x)           where exp is a state formula
    (\EE-elim)  F(y) => G |= (\EE x : F(x)) => G    where y is a fresh (state) variable

"However, the introduction rule (which corresponds to refinement mappings) is notoriously incomplete because it only accounts for state-by-state witnesses whereas semantically one quantifiers over an entire behavior. One way to achieve completeness is to supplement these rules by construction for auxiliary (history, stuttering, prophecy) variables as described in [1,2]." ([1] = PMS and AV, [2] = SCP ch. 7.)

### 3.2 Merz's CF is not closure as written `[DERIVED]`

He retracted the *second* part of his first message, not CF. CF has two defects.

**Defect 1, too weak: y may stop short.** Nothing forces hy to reach length n, and `Min(n, Len(hy))` excuses it. Take F(x) == x = 0 /\ [][x' = x+1]_x and a behavior with x = 0, 7, 7, 7, ... For every suffix choose y = 0 forever, hy = <<0>>. Then F(y) and H(y,hy) hold, and Min(n,1) = 1 with hy[1] = 0 = hx[1]. So CF(x) is TRUE, while C(F) = F is FALSE on this behavior. A prover using CF as the definition would "establish" wrong closure facts.

**Defect 2, n is not frozen.** In TLA+, `LET n == Len(hx)` defines an operator; inside the inner `[]` it denotes the *current* Len(hx). The intended fixed length needs a rigid variable. Under the literal reading, if x changes infinitely often and y does too, y must agree with x forever, so CF is too strong: with S == [][x' \in {1,2,3} /\ x' # x]_x, L == []<>(x = 3) and x = 1,2,1,2,..., every prefix extends to S /\ L, but a y satisfying L changes infinitely often, hence must copy x and never equals 3. CF is FALSE, closure is TRUE.

Corrected version:

    CF(x) == \EE hx : /\ H(x, hx)
                      /\ [](\E n \in Nat : /\ n = Len(hx)
                                           /\ \EE y, hy : /\ F(y) /\ H(y, hy)
                                                          /\ [](\A i \in 1..Min(n, Len(hy)) : hy[i] = hx[i])
                                                          /\ <>(Len(hy) >= n))

Even corrected it is awkward to prove with: `\EE y,hy` sits under `[]`, so y must *restart* from x's first value at each instant and replay hx. In 2.1 the witness simply copies x until the cut. **Recommendation: use 2.1.**

### 3.3 "Q about the existential quantifier" (`q-about-existential-quantifier.txt`, 2021)

Merz, May 29 2021, then his correction of May 30: "I misspoke: even the implication `[](\E x : F) => \EE x : []F` is not valid in general, but it is valid if F is a state predicate, or somewhat more generally, if x does not occur in the scope of temporal operators." Counterexample: with v a state variable, `[](\E x : x = v /\ \E y : [](x=y))` is valid but `\EE x : [](x = v /\ \E y : [](x=y))` is not in general.
"For an arbitrary formula F(x), we only have `[](\E x : F(x)) => \EE x : [](\E y : y=x /\ F(y))`". "Sincere apologies: temporal quantifiers are really delicate!"
Also: `(\EE x : []F) => [](\E x : F)` is valid for F a state predicate; `\EE x : []<><<x' # x>>_x` is valid while `[]\E x : <><<x' # x>>_x` is a contradiction. **The former is exactly a CLOCK axiom.**

### 3.4 Other threads

- `correctness-of-refinement-mapping-2016.txt`, Merz, Feb 12 2016: "a simple history variable may be added using a rule such as `Init /\ [][Next]_v => \EE h : Init /\ h = h0 /\ [][Next /\ h' = f(h,v) /\ v' # v]_<<v,h>>` and the validity of this formula (for arbitrary h0 and f) is proved once and for all." Side conditions: "I'm assuming that h does not occur in Init, Next or h0 and that h' does not occur in f(h,v)." And: "the soundness of auxiliary variables is not checked by TLC but ensured by following syntactic patterns when introducing these variables"; "We expect TLAPS to be eventually able to prove such formulas but we first have to support standard first-order logic before we think about quantification."
- `STATE-keyword-2023.txt`, Lamport, Mar 6 2023: STATE "may be needed to reason about the temporal existential operator \EE, which TLAPS does not yet do, so it is treated as a keyword by the grammar." (Use: declaring the eigenvariable of EE-elim.)
- `tla-vs-ltl-2018.txt`, Merz: an encoding of Until by `\EE p,q,r`; "TLAPS doesn't support them either at this point, but eventually should".
- `axiomatization-isabelle-2022.txt`, about Merz's Isabelle/AFP TLA: history axiom `|- (I /\ [][A]_v) = (\EE h. ($h = ha) /\ I /\ [][A /\ h$ = hb]_(h,v))`. On the elimination rule eexE, Merz says the variant without `basevars` "is sound but weaker. The "basevars" predicate is a hack in order to distinguish state variables from other state functions. The predicate is used for reasoning about ENABLED". On prophecy: "I didn't dare write an axiom for them in Isabelle." He calls that part "really experimental".
- `decision-procedure-machine-closed-2024.txt`, Merz, Dec 17 2024: decidable for finite-state systems (monadic second-order logic; every prefix of a Buchi run extends to an accepting run); "I do not know of any tool that implements such a check." He knows of no system spec for which the WF/SF-on-subactions condition is unsatisfactory.
- `safety-liveness-decomposition-2020.txt`, Lamport, Aug 9 2020: a non-machine-closed pair, S == (x \in {1,2}) /\ [][x' = x + x]_x, L == <>(x = 17). **Good negative test.** He also allows "A => Next is true for all reachable states of S".
- `weird-trick-2023.txt`, Wayne: writing WF_vars(Next /\ A) always gives a subaction.
- `pluscal-refinement-2023.txt`, Merz: "RefinedSpec => \EE pc : GeneralSpec. Unfortunately, no TLA+ verifier handles the \EE quantifier".
- Also saved: prophecy threads (2020), prefix-safety-properties (2020), multi-level-refinement (2021), tlaps-project-status (2015), verifying-fairness (2021), both-branches-possibility (2017), enabled-prime (2026).

Coverage: the group's own search was run with about a dozen queries; first result page only. No thread was found that gives a proof-rule set for `\EE` in TLAPS beyond the above.

## 4. Worked example: counter with weak fairness

    S(x) == x = 0 /\ [][x' = x+1]_x          L(x) == WF_x(x' = x+1)

Goal: `S(x) => \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)`.

### 4.1 What the witness must be

y copies x while b holds and counts forever afterwards.

**A state function of (x,b) is not enough.** Take x = 0 forever and b falling once. After the fall, x and b are constant, so any state function of them is constant, but L(y) needs y to change infinitely often. AV §5.4 p.46 says the same of refinement mappings: "if all the variables of Spec_1 stop changing, then no expression defined in terms of those variables can keep changing forever."

**A history variable driven by (x,b) is not enough either.** HIST-introduced variables change only when v = <<x,b>> changes; same counterexample.

**A clock is needed.** Introduce t with infinitely many steps independent of x, b, and recurse over v = <<x,b,t>>:

    Clock(t)       == t = 0 /\ [][t' = 1-t]_t /\ []<><<t' = 1-t>>_t
    Rec(x,b,t,y)   == y = x /\ [][v' # v /\ y' = IF b' THEN x' ELSE y+1]_<<v,y>>

**Extra stuttering states?** No. Behaviors are infinite, so on the *given* state sequence one sets t_i = i mod 2 and y by recursion. All witnesses are pointwise; the freedom of `\EE` to insert stuttering is not used. What is needed is a variable that moves during steps that stutter for x and b.

**Prophecy?** No. The cut gives the past, and the future is chosen by us.

### 4.2 Derivation

    1. CORE    S(x) /\ Cut(b) /\ Clock(t) /\ Rec(x,b,t,y) => S(y) /\ L(y) /\ [](b => y = x)
    2. EE-I    ... => \EE y : S(y) /\ L(y) /\ [](b => y = x)
    3. EE-E    S(x) /\ Cut(b) /\ Clock(t) /\ (\EE y : Rec(x,b,t,y)) => <same>
    4. HIST    \EE y : Rec(x,b,t,y)
    5. EE-E    S(x) /\ Cut(b) /\ (\EE t : Clock(t)) => <same>
    6. CLOCK   \EE t : Clock(t)
    7. AA-I    b does not occur in S(x)

Line 2 in detail: the matrix after introduction binds a new y; the instance is the variable y itself.

CORE uses the invariant `b \in BOOLEAN /\ x \in Nat /\ y \in Nat /\ (b => y = x)` and four action lemmas (invariance; every step is [y'=y+1]_y; a clock step with ~b is a <<y'=y+1>>_y step; ~b is stable). PTL then gives []<><<y'=y+1>>_y, which implies WF_y(y'=y+1) **without evaluating ENABLED**.

### 4.3 Checks `[CHECKED]`

Files in `/home/user/ee-work/notes/T5-examples/`.

- `CounterMC.tla` (CORE). tlapm 1.6.0-pre release binary (`--version` prints 342a744, downloaded from the GitHub releases; the local tree had no built tlapm yet): "All 21 obligations proved."
- Negative controls, same prover: removing Clock fails (1 obligation); replacing `<>(b = FALSE)` by TRUE fails (1); y+2 instead of y+1 fails (2).
- `ModMC.tla` (counter modulo 3), TLC, 24 distinct states: `Spec` satisfies Safe, Live, Agree. `SpecNoClock` violates Live (b falls, then stuttering). `SpecNoCutEnd` violates Live (b TRUE forever).

Not checked: the quantifier steps 2-7 (no tool supports them), section 2.2, and the general schemes in 4.4.

### 4.4 Generalization `[DERIVED]`, not mechanized

- **One WF on Next.** y' = IF b' THEN x' ELSE IF ENABLED <<Next(y)>> THEN CHOOSE w : Next(y,w) /\ w # y ELSE y. Needs Next as an explicit two-state relation, and ENABLED <<Next>>_y rewritten to \E w. For several variables, take y a tuple-valued variable or quantify several variables.
- **Finitely many WF.** Add a scheduler component. WF_i holds if infinitely many turns go to i and, at each, A_i is taken if enabled.
- **SF.** Plain round-robin on *current* enabledness is wrong: A_i may be enabled infinitely often but never at its own turn. Options: (a) SCP's lookahead, where at turn i one follows a path to a state enabling A_i; needs reachability inside CHOOSE; (b) a priority queue: at each tick take the enabled action executed least recently. For finitely many actions, an action enabled infinitely often rises past everything above it and is taken. A history variable suffices in both cases; still no prophecy.
- Doing this by hand per spec is heavy. A trusted rule for CS Prop. 1 / SCP Thm 4.7 would reduce the proof to `Init /\ [][Next]_v => [](ENABLED <<A_i>>_v => ENABLED (<<A_i>>_v /\ [Next]_v))` per fairness conjunct, or to `<<A_i>>_v => Next`. The meta-theorem is published with proof; the risk is in matching its side conditions (v contains all variables; countable index set; the subscript of WF/SF; S literally Init /\ [][Next]_v).
- For arbitrary L (not fairness) use OFR Prop. 3: find fairness L1 with S /\ L1 => L.

## 5. Primitive rules and side conditions

| Rule | Statement | Side conditions |
|---|---|---|
| EE-I | F(e) => \EE y : F(y) | e a **state function** (no primes, no temporal operators); capture-free substitution, **semantic** under ENABLED/WF/SF (see trap 1) |
| EE-E | from H /\ F(z) => G infer H /\ (\EE y : F(y)) => G | z a flexible variable not free in H, G, `\EE y : F`; H and G stuttering invariant (trap 2) |
| HIST | \EE h : h = f /\ [][h' = g /\ v' # v]_<<v,h>> | OFR §2.4 p.1551: h not free in f nor v; h' not free in g; f, v state functions, g a transition function |
| CLOCK | \EE t : t = 0 /\ [][t' = 1-t]_t /\ []<><<t' = 1-t>>_t | none; closed formula |
| AA-I / AA-E | duals of EE-E / EE-I | same as the duals |

Sources: EE-I and EE-E are E1/E2 of TLA Figure 9 (p.34). HIST is OFR eq. (4): "If f and v do not depend on h, and g does not depend on h', then \EE h : Hist(h, f, g, v) is true for all behaviors."

Soundness of HIST: define h_0 = f(s_0), h_{i+1} = IF v(s_{i+1}) = v(s_i) THEN h_i ELSE g(s_i,s_{i+1},h_i). Every step satisfies the box. v need not contain the variables of g.

Soundness of CLOCK: t_i = i mod 2. CLOCK is not derivable from EE-I and HIST: on an all-stuttering behavior those only yield constant variables. It is the "infinite stuttering variable" of AV §5.4 pp.46-47 (WF_<<vars,s>>(UC_s)) and PMS p.23 (conjoin WF_<<s>>(s' # s)), and Merz's valid formula in 3.3.

### Soundness traps

1. **ENABLED and substitution.** In F(e), primed occurrences of y inside ENABLED (hence in WF/SF) are bound. Syntactic replacement gives wrong formulas. Even instantiating by a *variable* is unsafe if it already occurs in F: with F(y) == ENABLED (y' = 1 /\ x' = 2), F is TRUE for every y, but naive F(x) is ENABLED (x' = 1 /\ x' = 2), FALSE. The reverse polarity (negated ENABLED) proves falsehoods: naive ~ENABLED(...) is TRUE, giving `\EE y : ~ENABLED (y' = 1 /\ x' = 2)`, which is false. **EE-I must refuse, or expand ENABLED first, unless e is a variable not occurring in F.** In the counter proof the instance is always a fresh variable, so the restricted rule suffices.
2. **Raw actions in context.** `\EE` is defined up to stuttering. EE-E is justified only if H and G are stuttering-invariant TLA formulas. tlapm sequents may contain bare primed formulas. Example: `\EE y : y = 0 /\ <><<x' = x>>_y` is valid; a raw hypothesis that every step changes x contradicts the matrix pointwise although it is satisfiable. Reject action-level hypotheses that are not under []_v or <>_v.
3. **Eigenvariable freshness covers the whole context**, including hypotheses hidden or not cited, definitions, and enclosing NEW declarations.
4. **Do not box.** EE-E discharges a fact true of *one* behavior; F(z) must not become a necessitated fact for PTL. `[]\EE` and `\EE[]` do not commute (3.3).
5. **HIST with h' in g is inconsistent**: g == h'+1 yields h' = h'+1 on any v-change. Check after unfolding definitions, and inside ENABLED and higher-order operator arguments.
6. **f, g, e must be of the right level after expansion**: f state level, g action level without temporal operators.
7. **Closure definitions**: `<>(b = FALSE)` present, all free variables copied, S a genuine safety property. A user-written CF in the style of 3.2 would let one prove statements that are valid but do not mean machine closure.

### Suggested tests

- Positive: counter (section 4); [][x' = 1-x]_x with WF; SS clock HC.
- Must be unprovable: Lamport's S == x \in {1,2} /\ [][x' = x+x]_x with L == <>(x = 17); SS (8.40): (x = 0) /\ [][x' = x+1]_x /\ WF_x((x > 99) /\ (x' = x-1)), pair not machine closed (SS p.112).
- Must be rejected: HIST with h' in g; EE-I across ENABLED; EE-E with z free in G.

## 6. Open points

- UNCERTAIN: the `-+->` formula (2.2) and the SF priority-queue scheme (4.4) are argued, not checked.
- UNCERTAIN: whether tlapm's parser and elaborator accept `\EE` below `=>` and `\AA` together with second-order parameters F(_) in the needed forms; not tested here.
- Design choice: expose machine closure through 2.1 with user-supplied witnesses, or also as a trusted fairness rule (CS Prop. 1).
- Design choice: give CLOCK its own rule, or a combined "history over an infinite stuttering variable" rule.
