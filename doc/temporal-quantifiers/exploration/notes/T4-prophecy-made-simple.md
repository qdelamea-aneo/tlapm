# T4 - "Prophecy Made Simple" (Lamport & Merz, 22 June 2020)

Source: `/home/user/biblio/prophecy-made-simple.pdf` (33 PDF pages; PDF page = printed page + 2). It is byte-identical to `lamport.azurewebsites.net/pubs/simple.pdf`. The published version (ACM TOPLAS 44(2), June 2022) was not obtained (dl.acm.org not tried; outside the reachable hosts), so differences from it are UNCERTAIN.
All page numbers are **printed** pages. Formulas of pp. 12-30 were checked against the page images; pp. 1-11 only against the text extraction.
"PMS" = this paper; "AUX" = "Auxiliary Variables in TLA+" (`auxiliary-variables.pdf`); "ER" = Existence of Refinement Mappings.

Provenance tags: **[PAPER]** = stated by the paper. **[MINE]** = my own analysis, with a proof or check given here. The paper contains NO inference rule in the form a prover needs; every numbered rule in section 9 is [MINE].

---------------------------------------------------------------------
## 0. Answers in brief

1. PMS never proves `Spec <=> \EE p : Spec^p` inside the logic. It argues semantically (condition AX, p.13): "p always makes the correct prediction".
2. `\EE`-introduction with a state-function witness plus `\EE`-elimination CANNOT produce history, prophecy or stuttering variables. More primitives are needed.
3. A very small sufficient basis [MINE]: one axiom **TRACE** (a step counter plus a rigid function recording the values of a state function) gives history AND prophecy variables as derived theorems. One axiom **STUT** gives finite stuttering variables, one axiom **TICK** gives infinite stuttering. Side conditions are purely syntactic for TRACE and TICK (freshness, level <= 1); STUT has one additional semantic premise (`[](N \in Nat)`), an ordinary proof obligation.
4. Soundness hazards found in the literal text (details in section 8):
   - prophecy rule is false when the prediction set P is empty (also a gap in AUX (4.9));
   - `Tail(<<>>)` in the sequence rule is unspecified in standard TLA+;
   - AX(2) read literally is false for overlapping actions;
   - `\EE`-elimination is unsound if the goal or a context hypothesis is a bare action (primes outside `[]_v`): explicit exploit in 8.5;
   - "backward" (relational) generalisations of prophecy are unsound without a finiteness condition.

---------------------------------------------------------------------
## 1. Semantics used by the paper

- State = assignment of values to ALL variables; behavior = infinite sequence of states; specs are predicates on behaviors, required to be stuttering-insensitive (p.3). S1 implements S2 iff `S1 => S2` is valid (p.4).
- (2) `Init /\ [][Next]_<x>` ; (3) `Init /\ [][Next]_<x> /\ L`, L = "supplementary property", *not required to be a liveness property* (p.5).
- **Definition of `\EE`** (p.5), quoted: "The approximate definition is that `\EE y : F` is true of a behavior s iff there exist assignments of values to y in the states of s (a separate assignment for each state of s) that make the resulting behavior satisfy F. This definition is wrong because it doesn't ensure that `\EE y : F` is stuttering-insensitive. The correct definition is that **s satisfies `\EE y : F` iff there is a behavior t stuttering-equivalent for F to s and assignments of values to y that makes t satisfy F**."
- For a list, `\EE y1,...,ym : F == \EE y1 : ... \EE ym : F`.
- (4) `IS == Init /\ [][Next]_<x,y> /\ L`, `S == \EE y : IS`; x (external) and y (internal) are disjoint.
- Rigid `\E` (p.27): "A behavior satisfies `\E n : F` iff there is a value of the constant parameter n (the same value in every state) for which s satisfies F." `\E n \in P : F == \E n : (n \in P) /\ F`, "where P is a constant expression ... not containing n".

## 2. Everything the paper says as a proof rule about \EE

| Rule | Text | Where |
|---|---|---|
| Elimination | "The quantifier `\EE` obeys the same rules as the quantifier `\E` of ordinary math. By those rules, since seq is not a variable of A, to show `(\EE seq : IB) => A` it suffices to show `IB => A`. (This is also easy to see from the definition of `\EE`.)" | pp.7-8 |
| Introduction | To show `IB => \EE num,sum : IA` it suffices to find expressions num-bar, sum-bar "containing only the (unprimed) variables of IB" such that (RM) if s1,s2,... satisfies IB then s1[[num<-num-bar, sum<-sum-bar]],... satisfies IA | p.8 |
| Aux variable use | To show `A => B`, construct A^a with `A <=> \EE a : A^a` and show `A^a => B`; valid "assuming that a is not an (external) variable of B" | p.12 |
| Rigid `\E` elimination | "To prove `(\E n \in P : F) => G`, it suffices to assume `n \in P` and prove `F => G`." "holds for any temporal logic formulas F and G and constant expression P" | p.27 |
| Rigid / flexible | (19) `\E n \in P : T1(n)` is equivalent to `\EE p : (p \in P) /\ [][p'=p]_p /\ T1(p)` | p.28 |

The paper does not restate the freshness of n in G for rigid elimination. It is obviously needed.

"The same rules as ordinary `\E`" needs a caveat: ordinary `\E`-introduction with an arbitrary term t is valid for `\EE` only for a **state function** t. The paper respects this ("unprimed").

## 3. Refinement proof obligations (p.11-12)

IS1 = Init1 /\ [][Next1]_<x,y> /\ L1, IS2 = Init2 /\ [][Next2]_<x,z> /\ L2, S1 = \EE y:IS1, S2 = \EE z:IS2; "the lists y and z contain no variables of x".

    I1.  Init1 => Inv
    I2.  Inv /\ Next1 => Inv'
    RM1. Init1 => (Init2 with z <- zbar)
    RM2. Inv /\ Inv' /\ Next1 => ((Next2 with z <- zbar) \/ UC<x, zbar>)
    RM3. Init1 /\ [][Next1]_<x,y> /\ L1 => (L2 with z <- zbar)

Inv is over x,y; each zbar_i is an expression over x,y (state function). When RM1-RM3 hold, "IS1 implements IS2 under the refinement mapping z <- zbar".
- Substitution primes: "replacing num' by num-bar' ... the expression obtained by priming all the variables in num-bar" (p.9).
- **Soundness point [MINE]**: the primary definition is the semantic one (RM, p.8: evaluate in the modified states). For L2 containing WF/SF/ENABLED, textual replacement of z' by zbar' *inside ENABLED* does not agree with it: z' is bound by ENABLED. `(ENABLED (z'=1 /\ x'=x))` with z<-x must be TRUE, whereas the naive `ENABLED (x'=1 /\ x'=x)` is `x=1`. `\EE`-introduction must therefore use the capture-avoiding substitution that rewrites ENABLED/WF/SF (as INSTANCE does), or refuse when the bound variable occurs under ENABLED/WF/SF/\cdot.
- Omitted stuttering case: RM2 can be shown only for Next1 steps because UC<x,y> => UC<x,zbar>, which holds *because* zbar contains only variables x,y (p.8). If zbar mentions a variable not in the subscript of the implementing spec, RM2 is insufficient.

## 4. Adding an auxiliary variable: the general scheme (p.12-13)

    (12)  IS^a == Init^a /\ [][Next^a]_<x,y,a> /\ L          -- same L, untouched
    (13)  Init^a == Init /\ J                                 -- J over x,y,a
    (15)  A^a == A /\ B   for every elementary action A       -- B over x,y,a, primed or not

"Next as a disjunction of elementary actions, where we consider existential quantification to be a disjunction". (15) is for history and prophecy variables.

What must be shown: `\EE a : IS^a <=> IS`; "Since IS^a and IS have the same supplementary property L, it suffices to show their equivalence with L removed". (Tacit: a does not occur in L, Init, Next, x, y. Tacit also: L is stuttering-insensitive.)

- **AV1.** Any behavior satisfying SM1 and SM2 for IS^a satisfies them for IS.
- **AV2.** From any behavior s satisfying SM1, SM2 for IS we can obtain s^a satisfying SM1, SM2 for IS^a "by adding stuttering steps and assigning new values to the variable a in the states of the resulting behavior".
- AV1 is implied by (13) and (15). AV2 is implied by:
- **AX.** For any s1,s2,... satisfying SM1, SM2 for IS there is s1^a,s2^a,... with each si^a the same as si except for the value of a, and (1) s1^a satisfies Init^a; (2) "for each elementary action A and each step si,si+1 that satisfies A, the step si^a,si+1^a satisfies A^a".

[MINE] AV2 needs only that *some* satisfied elementary action A has its A^a satisfied, and only for non-stuttering steps; see 8.3.

Only the direction AV2 (`IS => \EE a : IS^a`) needs a new primitive. AV1 (`(\EE a : IS^a) => IS`) follows from `\EE`-elimination plus action-level implication (13),(15), plus `[..]_<v,a> => [..]_v` weakening.

### 4.1 History variables (p.14-15)
    Init^h == Init /\ (h = f)          f over x,y (unprimed)
    A^h    == A /\ (h' = F)            F over x,y primed+unprimed, and h UNPRIMED
Argument for AX: induction along the behavior; for a stuttering step h'=h. "If a step satisfies more than one elementary action, the value of h' determined by A^h for any of those actions can be used."

### 4.2 Simple prophecy variable (p.16) - the core rule
Next is a disjunction of elementary actions including A_i for i in a set P; p predicts "for which i the next A_i step occurs":
1. Conjoin `p \in P` to Init.
2. Replace each A_i by `(p = i) /\ (p' \in P) /\ A_i`.
3. Replace each other elementary action B by `(p' = p) /\ B`.

Justification given: "for any behavior satisfying IC there is a corresponding behavior satisfying IC^p in which p always makes the correct prediction". There are **no proof obligations** in this syntactic form: PMS states no "condition on each action". The predicted actions are literally indexed by P, so the existential condition `A => \E i \in P : Pred_A(i)` holds by construction. The explicit condition is AUX (4.9), p.25: `Spec => [][\A <<k;K>> : A => (\E i \in Pi : Pred_A(i))]_vars`, with A^p == A /\ Pred_A(p) /\ Setp_A, Setp_A being `p'=p` (allowed only when Pred_A(p) is TRUE) or `p' \in Pi`.

### 4.3 Impossible predictions (p.16-17)
S == (x=0) /\ [][(x'=x+1) \/ FALSE]_<x>, prediction set {go,stop}. If p = stop the behavior stutters forever, which S allows. With `WF_<x>(x'=x+1)` conjoined (17), S^p rules out p = stop, and `\EE p : S^p /\ WF` is still equivalent to `S /\ WF`. (17) is **not machine closed**; "Its weirdness is harmless", as S^p is used only for verification.

### 4.4 Sequence of prophecies (p.19)
`p = << >>` means "no prediction".
1. Conjoin `p = << >>` to Init.
2. Replace each A_i by `(p = << >> \/ Head(p) = i) /\ (p' = Tail(p)) /\ A_i`.
3. Replace each other elementary action B by either `(p' = p) /\ B` or `(\E i \in P : p' = Append(p,i)) /\ B`.
The paper stipulates `Tail(<< >>) = << >>` (p.18). See 8.2.

### 4.5 Set (function) of prophecies (p.20-21)
p is a function whose domain is the current set of pending items. The conjunct enforcing a prediction must be TRUE when the item is not in DOMAIN p. Input extends p by an arbitrary d \in P; the consuming action uses p(n) and removes n from the domain.

### 4.6 Arbitrary data structures (p.21-22) - the soundness-relevant bullets, quoted
- "A prediction predicts a value i for which the next step satisfying an action `\E i \in P : A_i` satisfies A_i. To add the prophecy variable, each A_i is modified to enforce this prediction."
- "An action or an initial condition that makes a prediction **must allow any value i in P** to be predicted."
- "Any action may remove a prediction and/or make a new prediction. An action that fulfills a prediction **must remove that prediction** and may replace it with a new prediction. Any other action may leave the prediction unchanged."
The data structure may be infinite. A special value `none \notin P` may denote absence of a prediction. Formal detail is deferred to AUX (conditions `ExistsGoodProphecy`, `IsDomInj`, `IsPredDom` of module Prophecy).

### 4.7 Stuttering variables (p.22-24)
Next = A \/ B \/ C, x = tuple of all variables, Init^s == Init /\ s=0, A^s == (s=s'=0) /\ A, B^s likewise.
- 4 steps after C: `C^s == ((s=0) /\ (s'=4) /\ C) \/ ((s>0) /\ (s'=s-1) /\ UC<x>)`
- 4 steps before C, where C = E /\ D, E a state predicate, "D is an action that is enabled in every state satisfying E":
      C^s == \/ (s=0) /\ E /\ (s'=4) /\ UC<x>
             \/ (s>1) /\ (s'=s-1) /\ UC<x>
             \/ (s=1) /\ (s'=0) /\ D
  In TLA+ one can take E = ENABLED C, D = C.
- "It is not hard to see that both of these constructions satisfy AV1 and AV2." (no proof)
- Counting may use other well-founded structures (sequences, sets, negative integers).
- **Infinite stuttering variable**: conjoin `WF_<s>(s' # s)` to the internal spec, for S1 behaviors that halt while S2's internal behavior must keep going.

[MINE] The enabledness requirement on D is not needed for the equivalence `S <=> \EE s : S^s`; only `C <=> E /\ D` is. (AV1: s=1 is reached only through E with x unchanged, so D fires with E true. AV2: insert the count only before actual C steps.) Without enabledness, S^s merely has additional dead ends, as with impossible prophecies.

### 4.8 Comparison
- History: function of past; J and B determine a. Prophecy: predicts which of a set of actions occurs next. Stuttering: the only one that lengthens the behavior.
- In the three undo examples, stuttering variables can replace prophecy variables (one stuttering step before each output, mapped to the input step), "only because they unrealistically make input steps internal while output steps are externally visible" (p.22-23).
- ER prophecy variables ran "backwards in time", needed finite internal nondeterminism, and also served to add stuttering. The new ones do not need finiteness.

## 5. Prophecy constants (section 6, pp.27-29)
S1: x=0 /\ [][x'=x+1]_x /\ Stops, Stops == <>[][x'=x]_<x>. IS2: x=0 /\ y \in Nat /\ [][y>0 /\ x'=x+1 /\ y'=y-1]_<x,y>; S2 == \EE y : IS2.
(18) `S1 => \E n \in Nat : [](x <= n)`. T1(n) == S1 /\ [](x <= n). Prove `n \in Nat |- T1(n) => S2` with y <- n-x. "The proof of S1 => S2 can be made completely rigorous in TLA".
General method: find constant P with `S1 => \E n \in P : T1(n)`, then prove `n \in P => (T1(n) => S2)`.
This needs only rigid `\E`-elimination + state-function `\EE`-introduction (the witness may contain the constant n): **no new primitive**, but (18) itself needs rigid quantifiers mixed with `<>[]` (commuting `\E n` with `<>`). Whether tlapm can currently do that is UNCERTAIN (not tested here).
Prophecy constants can predict the infinite future (for example, whether the behavior terminates), solving ER's non-internal-continuity example.

## 6. Completeness (section 7, pp.29-30), a sketch
For any S1 = \EE y : Init /\ [][Next]_<x,y> /\ L, if S1 implements S2, then history + prophecy (or prophecy constant) + stuttering variables suffice to have a refinement mapping, assuming the language is expressive enough. Essentially Hesselink's eternity variables. Construction: h counts steps (h=1 initially), and IS1^h equals

    \E s \in P : IS1^h /\ [](<<x,y>> = s_[h])     P = set of all behaviors satisfying IS1^h

then a stuttering variable aligns external steps and the mapping is read off from f(s). (Assumes Next allows stuttering steps and that IS1 never halts, via an infinite stuttering variable if needed.)
The authors dislike it as a *method*: "just places a state-based veneer over a behavioral proof ... It defeats the purpose of refinement mappings". It is nevertheless the key to a minimal *logical basis* (TRACE below), as users would only see the derived rules.

## 7. Examples in the paper

| Spec | Internal vars | Content |
|---|---|---|
| A (Fig.1) | num,sum | `in` goes rdy -> i \in Int -> rdy; output sets out' = sum'/num' (running average) |
| B (Fig.2) | seq | same, keeps the entire input sequence |
| B => A | mapping | num <- IF in=rdy THEN Len(seq) ELSE Len(Front(seq)); sum likewise with Sum. Needs invariant Inv (p.10) |
| A => B | history h | Init h=<<>>; Input: h'=Append(h,in'); Output: h'=h; mapping seq <- h |
| C (Fig.3), A~ = \EE in : A | in,num,sum | A plus Undo: in#rdy /\ in'=rdy /\ UC<out,num,sum> |
| C => A~ (Fig.4) | simple prophecy p \in {do,undo} | in <- IF p=undo THEN rdy ELSE in, others identity |
| D, E, E^p (Figs.5-7) | queue inq | sequence prophecy; inq <- OnlyDo(inq,p) |
| F, G, G^p (Figs.8-10) | set inset | function prophecy; inset <- {n \in inset : p(n)=do} |
| S1,S2 (Fig.11) | y | prophecy constant |
| Afek snapshot (section 5) | - | SimpleAfek => NewLinearSnap (history) => LinearSnap (prophecy p(r) = index of the snapshot that EndRead will return, then a stuttering variable) |

Typos in the paper to avoid copying: Fig.4 Next uses Input^p_A/Output^p_A but defines Input^p_C/Output^p_C; p.19 "IE implements ID" should be IE^p; Fig.10 Undo^p_G lacks its argument (n); p.17 the conjunct is written both WF_x and WF_<x>.

## 8. Soundness hazards

### 8.1 P must be non-empty [MINE, checked]
PMS p.16 says "for i in some set P" with no non-emptiness condition. If P = {}, then Init /\ p \in {} is FALSE, so S^p = FALSE while S may be satisfiable: `S <=> \EE p : S^p` fails. AUX (4.9) does not exclude it either: with Spec == x=0 /\ [][FALSE]_x and Pi = {}, (4.9) holds vacuously and `\EE p : SpecP` is FALSE. An axiomatised rule without `P # {}` proves FALSE. For the sequence rule, non-emptiness is needed iff some action appends; for function prophecies, iff some slot is created (`[Dom' -> {}]` is empty when Dom' # {}).
### 8.2 Tail(<<>>) [verified in the standard module]
Standard `Sequences.tla`: `Tail(s) == CASE s # << >> -> ...`, unspecified on `<< >>` (changed 4 June 2013). The literal step-2 of 4.4 with p = << >> then gives an unknown p', and the equivalence is not valid for every interpretation. Use `p' = IF p = << >> THEN << >> ELSE Tail(p)`.
### 8.3 AX(2) is too strong as written [MINE, checked]
If a step satisfies both A_1 and A_2 (i # j), AX(2) demands p=1 and p=2; likewise a predicted A_i that is also a B step. The *conclusion* is unaffected: replace "for each elementary action A satisfied" by "for some". Do not transcribe AX(2) as the premise.
### 8.4 A used prediction must be discarded, and any value must be allowed [PAPER + checked]
Using `p'=p` with an enforced prediction is wrong: this is AUX (4.7)'s restriction that (a) is allowed only if Pred_A(p) is TRUE.
Brute-force check (`transcribed/brute.py`; random v-lassos over 3 values, |P|<=3, existence of a p-labelling):

| Variant | Behaviors of S tested | with no p-witness |
|---|---|---|
| paper rule, P non-empty | 32177 | 0 |
| AX(2) read literally | 21583 | 8074 |
| prediction not discarded | 32154 | 2205 |
| P = {} | 19177 | 19177 |

(It searches for a witness without extra stuttering; for these forms none is needed for the positive row. For the failing rows, extra stuttering could in principle help; for P={} it cannot. For "not discarded" p is constant, so it cannot either. The literal-AX row tests AX itself, which has no extra stuttering.)
### 8.5 `\EE`-elimination requires stuttering-insensitive goal and hypotheses [MINE] - EXPLOIT
Rule: from `F => G` valid, h not free in G, infer `(\EE h : F) => G`. PMS takes for granted that G is a TLA formula. A prover whose sequents may contain bare actions must check it. Counterexample:

    F == h=0 /\ [][ \/ h=0 /\ h'=1 /\ x'=x
                    \/ h=1 /\ h'=1             ]_<<x,h>>
    G == (x' = x)          -- bare action, about the first step

`F => G` is valid (from h=0 the first step stutters or flips h leaving x unchanged). `\EE h : F` is valid (insert a stuttering step in which h flips). Elimination would yield `|- x' = x`: false. The same trick applies to a context hypothesis such as `x' = x+1` kept while introducing h. Hence side condition: **every formula of the sequent (goal and visible hypotheses) must be a state formula or a legal, stuttering-insensitive temporal formula; no bare action level (level 2), and no illegal temporal formulas like `[](x'=x)`**. Syntactic (level check plus "primes only under [A]_v / <A>_v / WF / SF / ENABLED").
### 8.6 No relational "backward history" rule [MINE]
The tempting dual of the history rule, "if every p' has a predecessor p with B(p,p'), then `\EE p`", is false over infinite behaviors: with `p \in Nat /\ p = p'+1` on every step of a non-halting S, each p' has a predecessor but no infinite descending sequence exists. ER needed finiteness (Koenig) for this. PMS avoids it because each prediction is about one *definite* future step and is afterwards discarded.
### 8.7 Freshness
p,h,s must not occur in Init, Next, L, the subscript v, P, f, or (when quantifying) y. In history, F must not contain h': `h' = h'+1`-like definitions collapse the spec to FALSE. In `Pred_A(i)`, i must not be under a prime or ENABLED, since replacing rigid i by flexible p would create p'. Same caveat for T1(n) -> T1(p) in (19).
### 8.8 Machine closure is lost
S^p with L is not machine closed (section 4.3), so `ENABLED`-based arguments about Next^p with L do not transfer, and one can only exclude bad predictions by liveness reasoning. It affects proof ergonomics, not soundness.

## 9. Primitive rules needed for full mechanical checking [MINE]

### 9.0 Baseline
**INTRO.** `F[e/y] => \EE y : F`. Syntactic: level(e) <= 1; capture-avoiding substitution, in particular ENABLED/WF/SF-aware (section 3); e may contain rigid parameters.
**ELIM.** From `Gamma, F |- G` infer `Gamma, \EE y : F |- G`. Syntactic: y not free in Gamma, G; Gamma, G satisfy 8.5.
Derivable from these: monotonicity, reordering, `S /\ \EE s : F <=> \EE s : S /\ F` (s not free in S) - so **L and invariants are transported at no cost** - and (19).

These two alone are insufficient. INTRO's witness is a function of the current state, so it cannot record the past or predict the future: `x=0 /\ [][x'=1-x]_x => \EE h : h=0 /\ [][x'=1-x /\ h'=h+1]_<<x,h>>` is valid but h is not a function of x.

### 9.1 TRACE (step counter + reified trace) - gives history and prophecy

    TRACE(v):   |-  \EE h : \E t :  /\ h = 0
                                    /\ [][ v' # v /\ h' = h+1 ]_<<v,h>>
                                    /\ []( h \in Nat /\ v = t[h] )

Side conditions, all syntactic: v is a state function (level <= 1); h (flexible) and t (rigid) do not occur in v. No semantic premise; the formula is valid, so it may be boxed.

*Soundness.* Let s0,s1,... be any behavior. Set h_0=0, h_{n+1} = h_n+1 if v(s_n)#v(s_{n+1}), else h_n. If h_m = h_n then v(s_m)=v(s_n), so t[h_n] := v(s_n) is well defined; choose t[k] arbitrarily for unreached k. t is a function on Nat (replacement; uses the standard semantics in which values form a full ZF universe). Conjunct 2 holds as steps with v unchanged leave h unchanged. No stuttering is inserted. QED.
It is the formula of PMS p.30 (with P unrestricted and h starting from 0). Strengthenings `t = [k \in Nat |-> t[k]]` are equally valid.

**Derived HISTORY** (f, F as in 4.1). Suppose A_j == Ahat_j(v,v') and F_j == Fhat_j(v,v',h). Define by recursion on Nat, with constant t: H[0] = fhat(t[0]); H[n+1] = Fhat(t[n],t[n+1],H[n]), with Fhat choosing one satisfied A_j. The INTRO witness is H[h]. (Uses `NatInductiveDef` in tlapm's `NaturalsInduction`.)

**Derived SIMPLE PROPHECY.** With constant P, c \in P, A_i == Ahat(i,v,v'):

    E(k)    == \E i \in P : Ahat(i, t[k], t[k+1])
    pbar(n) == IF \E k \in Nat : k >= n /\ E(k)
                 THEN CHOOSE i \in P : LET k == least k >= n with E(k) IN Ahat(i,t[k],t[k+1])
                 ELSE c
    witness p <- pbar(h)

Every obligation is a non-temporal action formula using v=t[h], v'=t[h+1]:
- pbar(h) \in P;
- a v-changing step satisfying some A_i: E(h) holds, so Ahat(pbar(h),v,v') and pbar(h+1) \in P;
- a v-changing step satisfying none (hence a B step): not E(h), so pbar(h+1)=pbar(h);
- v unchanged: h, hence pbar(h), unchanged.
The three first obligations were discharged by z3 (`transcribed/lem.py`: 3 x unsat; hypotheses consistent). It has not been run through tlapm.
Sequence/function prophecies: the same idea, each slot following its item forward through DomInj until consumed. The witness is definable by recursion over t, but the proof is heavier, and I have NOT carried it out: UNCERTAIN only as to effort.

If Next mentions variables outside the subscript, take v to be the tuple of all variables used; h then also counts steps changing only those, which is harmless.
Usage restriction: the user must supply operators Ahat(i,a,b) with Ahat(i,v,v') <=> A_i. With ENABLED inside A_i, this needs ENABLED eliminated first.

### 9.2 STUT (finite stuttering)

    STUT(v,N):  [](N \in Nat) =>
       \EE s : /\ s = N
               /\ [][ \/ s > 0 /\ s' = s-1 /\ v' = v
                      \/ s = 0 /\ v' # v  /\ s' = N' ]_<<v,s>>
               /\ WF_<<v,s>>( s > 0 /\ s' = s-1 /\ v' = v )      -- optional strengthening

Syntactic: v, N level <= 1; s not in v, N. Semantic premise: `[](N \in Nat)`.
*Soundness.* After the initial state and after each v-changing step, insert N copies of the state reached, N evaluated there; s counts N,...,0 over them, then stays 0 until v next changes. Finitely many copies per original step, so the result is an infinite behavior stuttering-equivalent to the original. WF holds because each countdown completes. QED. Without `N \in Nat` it is unsound (for example N = -1 or Infinity blocks every later change of v).
Combined with TRACE (apply to v^ = <<v,h>>, N a function of h,t), N can depend on the *next* step, so stuttering before C (N = 4 if the next step is a C step) is derived; the user-visible s of 4.7 is obtained through INTRO. General well-founded (Sigma,bot,decr) counters are derived by mapping the number of remaining steps to the value (AUX's `StutterConstantCondition` is then a proof obligation).

### 9.3 TICK (infinite stuttering)

    TICK(v):   |- \EE s : s = 0 /\ [][ s' = 1-s /\ v' = v ]_s /\ WF_s( s' = 1-s )

Syntactic: v level <= 1; s not in v. *Soundness:* insert one copy after each state and toggle s there. The paper's form `WF_<s>(s' # s)` follows. Needed only for halting S1 vs non-halting internal S2 (rare).

### 9.4 Alternative: larger direct rules
If TRACE is judged too exotic for users, provide the following as primitives instead (or, preferably, as library theorems derived from 9.1-9.2).

**HIST.** `Init /\ [][\E j : A_j]_v /\ L => \EE h : Init /\ h=f /\ [][\E j : A_j /\ h'=F_j]_<<v,h>> /\ L`.
 Syntactic: h not in Init,A_j,v,L,f; f level <= 1; F_j level <= 2 with h only unprimed (and not under ENABLED).

**PROPH-1.** Premises (i) `Pi # {}`; (ii) `S => [][\A j : A_j => \E i \in Pi : Pred_j(i)]_v`, S == Init /\ [][\E j : A_j]_v /\ L.
 Conclusion `S => \EE p : Init /\ p \in Pi /\ [][\E j : A_j /\ Pred_j(p) /\ Set_j]_<<v,p>> /\ L`.
 Syntactic: Pi constant level; p not in S, v, Pi, Pred_j; i in Pred_j(i) not under prime/ENABLED; Set_j is `p' \in Pi`, or `p'=p` only when Pred_j(i) is syntactically TRUE. Premises (i),(ii) are ordinary proof obligations.
 *Soundness:* p_n := the i (from (ii)) for the first v-changing step at or after n whose *chosen* action j has a non-trivial Set_j; an arbitrary element of Pi if there is none.

**PROPH-ARR.** As AUX module `Prophecy`: premises `S => [][A_j => ExistsGoodProphecy /\ IsDomInj /\ IsPredDom]_v`, plus non-emptiness of Pi [MINE]. Much larger trusted surface; prefer deriving it.

**GENERAL FORWARD RULE** (subsumes HIST; useful for machine closure): from state-level `Init => \E a : K(a)` and action-level `K(a) /\ Next /\ v'#v => \E b : K(b)' /\ B(a,b)`, infer `Init /\ [][Next]_v => \EE a : K(a) /\ [][Next /\ B(a,a')]_<<v,a>>`. Sound by induction with dependent choice. Here K(b)' primes only the state variables, not b. **There is no sound backward analogue** (8.6).

### 9.5 Sufficiency claim
INTRO, ELIM, TRACE, STUT, TICK, rigid `\E` rules, propositional temporal logic and action reasoning cover every construction in PMS: history, all prophecies, prophecy constants, stuttering, infinite stuttering. Relative completeness is inherited from section 6's sketch; it is NOT an independently verified theorem.
Minimality (informal argument, not a proof): TRACE and STUT are independent of the baseline (TRACE by the example in 9.0; STUT because INTRO and TRACE never lengthen a behavior: `x \in {0,1} /\ [][x'=1-x]_x => \EE m : ... two m-steps between x-steps` needs insertion). TICK is not subsumed by STUT, whose insertions are finite.

### 9.6 What the prover itself must support for the workflow
1. INTRO/ELIM with the checks above; NEW VARIABLE in ELIM.
2. Rigid `\E t` elimination over temporal formulas (t from TRACE becomes a NEW CONSTANT).
3. `[][A]_v` weakening / subscript change, `Inv` under `[]` (ordinary PTL plus action proof).
4. CHOOSE, least-element on Nat, recursive functions (existing library).
5. ENABLED-aware substitution for liveness parts L2.

## 10. Treatment of liveness
- L is copied unchanged into S^a (12). It refers to the original actions, not the A^a, so S^a is not in normal form and, for prophecy, may not be machine closed.
- Only the safety machine needs AV1/AV2.
- The liveness part of refinement is RM3, with no method given: "We will be concerned only with the safety part" (p.5).
- With 9.0's derived rule `S /\ \EE s : F <=> \EE s : S /\ F` the treatment of L is automatic. Stuttering-insensitivity of L is essential for STUT/TICK: L must be a legal TLA formula.

## 11. Mechanical verification statements in the paper
- p.2: "It is easy to write our examples in TLA+, and their correctness has been checked with the TLA+ tools. Since the examples are written somewhat informally here, we cannot be sure that they have no errors."
- p.24: "formal TLA+ specifications are in [12]" (= AUX).
- p.30: prophecy constants encode specs "whose states are impossibly complex" for a model checker.
- p.1 (introduction) also mentions verification "by rigorous proof or model checking" in general terms.
- TLAPS is not mentioned in PMS. AUX p.7: "there's little reason to do it since the TLA+ tools cannot check specifications written with \EE. (The TLAPS proof system may eventually be able to reason about it.)"
- No mechanical proof of any `\EE` equivalence is claimed anywhere in PMS.

## 12. Files obtained
Under `/home/user/ee-work/aux-specs/prophecy-simple/`:
- PMS has **no accompanying modules of its own** (its reference [12] points to AUX's page).
- `auxiliary.zip` (from lamport.azurewebsites.net/tla/auxiliary/), unpacked in `zip/`: Prophecy, Stuttering, MinMax1, MinMax2, MinMax2H, SendInt1, SendInt2, SendInt1P, SendSet, SendSetUndo, SendSetUndoP, SendSeq, SendSeqUndo, SendSeqUndoP, Hour, HourMin, Linearizability, LinearSnapshot, NewLinearSnapshot, NewLinearSnapshotPS, AfekSimplified, AfekSimplifiedH (.tla, .pdf, toolbox models). `\EE` occurs only in comments. The only TLAPS proof is `Next <=> Nxt` in NewLinearSnapshotPS.tla:54-55.
- `paper/`: simple.pdf and .txt, auxiliary.html.
- `transcribed/` [MINE]: PMS_A, PMS_C, PMS_Cp (Figs. 1,3,4; out is a pair `<<sum,num>>` instead of a quotient), config, brute.py, lem.py. TLC: `ICp => M!IA` holds for Val={0,1,2}, num bounded by constraint 3 (72 distinct states); the identity mapping instead of the paper's mapping is rejected.

## 13. Open questions
1. Is TRACE acceptable to upstream as one trusted axiom, or are HIST / PROPH-1 / PROPH-ARR preferred as built-in rules?
2. Can tlapm eliminate a rigid `\E t` over a temporal formula, and prove (18)-style commutations of `\E n` with `<>`?
3. How does tlapm currently substitute under ENABLED/WF/SF? INTRO depends on it.
4. Can tlapm reject bare-action goals and hypotheses when applying ELIM (8.5)? Should be a red-team test.
5. Effort of deriving function-valued prophecies from TRACE.
