# C4 - Isabelle, library, tests, docs, history and upstream discussions around \EE

Sources: local checkout /home/user/tlapm at 3d9a552 (paths below are relative to it). Upstream `main` is now at
342a744 (2026-12-18), 31 commits ahead; those commits touch only src/sany/*, src/expr.mli, src/expr/e_parser.mli,
library/TLAPS.tla (pragmas) under src/ and library/. So "main == upstream" is slightly stale.
Experiments (section 6) used an existing build of upstream 342a744, default (non-SANY) parser.

## 0. Bottom line
- \EE/\AA are parsed, printed, substituted, fingerprinted and level-checked (`Tquant`), but NO deduction rule exists.
  No backend interprets them. Today their only provable use is as an opaque atom under PTL.
- No past branch, commit message or pragma attempts \EE reasoning (local fork branches + upstream clone searched).
- The maintainers never rejected it: Merz says TLAPS "eventually should" support it (2018), and in Oct 2026 stated the
  two basic rules. The gap is prioritisation, not a stated design objection.
- Merz's HOL-TLA contains a ready-made precedent for the rule set: intro, elim, history axiom.

## 1. Isabelle

### 1.1 The object logic is constant-level only
- isabelle/ROOT: session "TLA+" loads `Constant` and `Zenon`. Constant.thy: "Main theory for constant-level
  Isabelle/TLA+", importing IntegerDivision, CaseExpressions, Strings.
- DEVELOPING.md describes isabelle/ as "Embedding of non-temporal parts of TLA+ in Isabelle".
- One type `c` for all values (README.html: "a single type c that represents the universe of 'constants'"). No behaviour,
  state, flexible variable, prime, [], ENABLED or \EE. grep for these in *.thy finds only CASE-arm `[]`, list `[]`, and a
  commented-out `Spec` in examples/AtomicBakeryG.thy (l.180-182), where actions are encoded by hand as
  `Next(unread,...,unread',...)`, primes being ordinary identifiers.
- Consequence: no kernel can currently check a \EE rule. A new rule is trusted tlapm code, unless one builds a new
  semantic theory. deps/isabelle holds only build files (no sources of a temporal logic).

### 1.2 The Isabelle backend (src/backend/isabelle.ml)
- l.129 Prime/StrongPrime and l.146 UNCHANGED: `assert false` (removed earlier by the action front end).
- l.139-165: Leadsto, ENABLED, \cdot, -+->, [], <> -> `failwith_unsupp` (a Failure).
- l.300-305: `Tquant` -> `raise (Unsupported "\\\\EE")` (or \\AA).
- `Sub/Tsub/Fair` print `a'box'sub`, `a'wf`...: names defined in no theory, so Isabelle would reject them.
- Asymmetry: in the hypotheses of the outer sequent, `Unsupported` drops the fact
  ("(* omitted temporal assumption : ... *)", l.522-531), which is sound (weaker context). In the goal, thy_temp turns it into a
  failure ("isabelle : unsupported operator \\EE"). In inner sequents nothing catches it.
- `Flex nm` is emitted as two unrelated constants: `fixes x x'`.
- Temporal operators do reach first-order backends only after coalescing has replaced them by opaque identifiers.
  In the experiments a bare \EE was NOT coalesced for these backends: they saw it and refused.

### 1.3 Other backends
- zenon.ml:299 `Tquant _ -> unsupp "\\AA or \\EE"`; thf.ml:392 lists Tquant with unsupported nodes; SMT answers
  "Backend.Smtlib: Unsupported expression".
- ls4.ml:285-289: "TLAPM does not handle yet temporal quantifiers" / "cannot handle temporal quantifiers" then failwith.
  This text is already in the initial snapshot c9f82ae (2019). Not reached in the experiments: PTL abstracts \EE first.

### 1.4 Precedent: HOL-TLA (Merz 1998, unrelated to TLAPS)
https://isabelle.in.tum.de/library/HOL/HOL-TLA/TLA.html, section "Flexible quantification". Axioms, verbatim:
```
aall_def: "TEMP (AAx. F x) == TEMP ~ (EEx. ~ F x)"                 (AA/EE written as double-struck symbols)
eexI:     "|- F x --> (EEx. F x)"
eexE:     "[| sigma |= (EEx. F x); basevars vs;
             (!!x. [| basevars (x, vs); sigma |= F x |] ==> (G sigma)::bool) |] ==> G sigma"
history:  "|- EEh. Init(h = ha) /\ [](ALL x. $h = #x --> h` = hb x)"
```
(ASCII transliteration; x ranges over `'a stfun`, i.e. state functions.) Derived: aallI, aallE, eex_mono, aall_mono,
historyI, and an example (existence of a clock). Remarks for the designer:
- eexE is per-behaviour (same sigma in premise and conclusion), G does not depend on x.
- `basevars (x,vs)` states that x is an independent variable. Merz (2022 thread, section 5): "a hack in order to
  distinguish state variables from other state functions. The predicate is used for reasoning about ENABLED"; the version
  without basevars is "sound but weaker".
- HOL-TLA axiomatises "raw", stuttering-sensitive TLA. Its history axiom has a bare `[]` over an action, which is not TLA+.
  Do not transcribe it literally: TLA+ needs `[][...]_<<h,v>>`.
- The AFP entry (Grov & Merz; stuttering-invariant) has, as quoted on the list:
  `(I /\ [][A]_v) = (EE h. ($h = ha) /\ I /\ [][A /\ h$ = hb]_(h,v))`. Not checked at source (isa-afp.org not tried).
- No prophecy axiom exists. Merz: "I didn't dare write an axiom for them in Isabelle". He also calls the state-variable
  quantification part "really experimental" and says the theories "have not been used for any serious verification attempt".

## 2. Standard library
- TLAPS.tla: no \EE and no \AA. Pragmas are `Name == TRUE (*{ by (prover:"...") }*)`; parameterised ones use `@`.
  A pragma is therefore just TRUE for SANY and TLC. This is the natural way to add a \EE rule without a syntax change.
- Temporal: `LS4`, `LS4T(X)`, `PTL` (prover "ls4").
- ENABLED/\cdot family: `ExpandENABLED`, `ExpandCdot`, `AutoUSE`, `Lambdify`, `ENABLEDaxioms`, `ENABLEDrewrites`,
  `ENABLEDrules`, `LevelComparison`, plus `EnabledWrapper(Op(_)) == FALSE`, `CdotWrapper(Op(_)) == FALSE`
  (internal representation) and `Trivial`. The documentation there says Lambdify "is sound for occurrences of ENABLED
  and \cdot that are not nested".
- These ENABLED pragmas are the closest architectural precedent: soundness-critical reasoning in trusted OCaml, selected by
  a pragma, dispatched in src/backend/prep.ml (l.1078-1098, 1233-1358, 1586-1598, 1781-1804). ENABLEDrules checks its
  context (l.1277 "ENABLEDrules depends on assumptions of level > 1").
- Real theorems: only `SetExtensionality` and `NoSetContainsEverything`. RuleTLA1, RuleINV1/2, RuleWF1, RuleSF1, RuleWF2, RuleSF2,
  RuleInvImplication, RuleStepSimulation and PropositionalTemporalLogic are AFTER the module's closing ====, hence dead text,
  headed: "the TLA proof rules below are superseded by the PTL decision procedure, and their formulation is unsound for the
  semantics of temporal reasoning that TLAPS adopts." LESSON: ASSUME F PROVE G theorems with unboxed temporal/action
  hypotheses are the trap; a library-only encoding of \EE rules must respect boxed-context semantics.
- RealTime.tla:15 is the only \EE in library/: `IN \EE t : Timer(t) /\ MaxTime(t) /\ MinTime(t)` (RTBound).
- Other modules (Bags, FiniteSets, Sequences, NaturalsInduction, WellFoundedInduction): nothing temporal.

## 3. Tests, examples, documentation

### 3.1 Test layout and format (test/README, test/TOOLS)
- `*_test.tla` (302 tracked): after the final ==== put directives. `command:`, `stretch:`, `result: N`, `stdout:`, `nostdout:`,
  `stderr:`, `nostderr:`, `nostd*:`, `check:`, `known: <URL>`; a space after the colon is mandatory.
  Default command `${TLAPM} --toolbox 0 0 --nofp ${FILE} --stretch ${STRETCH}`; default checks: exit code 0,
  no "ending abnormally", no "status:failed".
- `*_stest.tla` (146 tracked), in test/soundness_tests: each states ONE FALSE theorem; passes iff at least one obligation is
  not proved. Directives: `flags:`, `known:`. Run by do_soundness_tests, JUnit report under
  _build/default/test/test_reports/tmp/.
- `known: URL` inverts the result (documents an unfixed bug, and fails when the bug disappears).
- In --toolbox mode exit code is 0 even when obligations fail (seen in section 6): look at `@!!status:`.
- Directories: fast/{basic,enabled_cdot,fingerprint,language,regression}, medium, slow, bugs (negative), unit (a_lang ...
  i_sequences, one obligation each), parser (OUnit, syntax_corpus), sany (parser comparison), cli, regression_tests.
- Single test: `make -C test fast/basic/true_test.tla`, i.e. `env TEST_CASE=<path> dune runtest -f`. Without dune:
  `cd test && USE_TLAPM=... USE_LIB=../library ./TOOLS/do_tests <dir-or-file>` (same for do_soundness_tests).
  `make test-fast` = `make -C test fast`; `make test-fast-basic`; `make test-inline` = `dune runtest src`; `make test` = all.
  I read these but did not run the harness.
- Currently open `known:` bugs: 33 files -> issue #338 (boxing/closure and related), 8 -> #310 (bound-variable capture), 1 -> #213,
  2 -> PR #346, 1 -> parser. #310 and #338 concern binders and boxing, i.e. exactly what \EE will touch.

### 3.2 Every existing mention of \EE / \AA
- test/parser/syntax_corpus/quantification.txt:277-278 (syntax only).
- test/fast/language/SubrefLL_test.tla:227: `Def23 == \EE x , y, z : ...`, used through subexpression names `Def23!(2,3,4)!1!1`.
  This instantiates flexible bound variables with constants: positional subexpressions treat them as parameters.
- test/fast/language/INSTANCE_shift_due_to_omitted_modunits_test.tla:21: `\EE x: LET Q == INSTANCE Inner WITH y <- x IN Q!A`;
  checks only `nostderr: Assertion failed`, not a proof. Note Q!A is `y'`, an odd body for \EE, accepted today.
- examples/two_phase/Alternate.tla:25-32 (Lamport): "A philosophically correct spec would actually be \EE v : Spec ... However,
  engineers are interested in what works, not what is philosophically correct, so we don't worry about this."
- library/RealTime.tla:15; doc/web/sany.xsd:1294-1295 (`$TemporalExists`, `$TemporalForall`);
  doc/presentations/2014-QM/tla.tex:81 (`\AA == ~\EE~`). doc/keappa08 hits are LaTeX macros for derivations, not \EE.
- No test exercises \EE semantics, and no soundness test mentions it. This must be written from zero.

### 3.3 Refinement and auxiliary variables in examples
All refinement proofs avoid \EE through `INSTANCE ... WITH` and prove `Spec => A!Spec`: two_phase/TwoPhase.tla:101-125, TPCommit/*,
ByzPaxos/{VoteProof,PConProof,BPConProof}.tla, Channel/BoundedBuffer.tla.
- BPConProof.tla:617-631: a direct mapping "would require adding a stuttering variable. Instead, ..." the definition is adjusted.
- BPConProof.tla:38 good/malicious acceptors as "prophecy" constants; PConProof.tla:146 avoids "a history variable".
- These are ready-made candidates for realistic experiments.
- examples_draft/FOLTL.tla: first-order temporal lemmas (STL6_gen, LATTICE, Barcan) with the workarounds needed today
  (HIDE DEF "necessary due to coalescing problem"; hypotheses moved into implications for PTL).

### 3.4 What the documentation claims
- doc/web/.../Unsupported_features.html:33-35: "ENABLED, \cdot (action composition), and many temporal operators are
  unsupported." It never names \EE. Same page: "In an ASSUME, tlapm accepts NEW STATE, NEW VARIABLE, NEW ACTION, and NEW
  TEMPORAL declarations but does not handle them correctly" and "Parameterized instantiations of theorems are not handled
  correctly". Partly outdated, but `NEW VARIABLE` is precisely what \EE-elimination needs: audit it.
- Home.html still says TLAPS "does not perform temporal reasoning" (outdated since 1.3.0, LS4).
- todo.txt: temporal operators "To be handled by specific front end(s)"; Reals and "MODULE RealTime - No support".
- doc/vstte12/tlaps.tex ~l.1060: "It is not obvious how best to extend natural deduction to temporal logic."
- doc/presentations/2011-augsburg/tlaps.tex: "encode semantics of temporal logic in Isabelle/TLA+" announced as future work; not done.

### 3.5 Coalescing paper: the maintainers' own view of \EE (important)
doc/arqnl14/final.tex (Doligez, Kriener, Lamport, Libal, Merz; https://arxiv.org/abs/1409.3819):
- l.824-830, published text: "We do not allow quantification over flexible variables, so our flexible variables are really
  'flexible function symbols of arity 0'. While TLA+ allows quantification over flexible variables, it can be considered as
  another modal operator for the purposes of coalescing." This justifies abstracting \EE as an opaque atom.
- l.1027-1035, LaTeX comment signed LL: "we don't need to consider quantification over flexible variables. With set theory +
  FOL, quantification over rigid variables gives you all the expressiveness ... you just quantify over a rigid variable whose
  value 'predicts' the sequence of values assumed by the flexible variable."
- l.1037-1040, comment signed SM: "I simply didn't introduce flexible quantifiers because I didn't know if we had anything
  interesting to say ... have you thought about coalescing formulas with flexible quantifiers?"
- l.605-610: coalescing "cannot support proof steps that rely on the interplay of the sublogics".
- Condition for soundness of the abstraction: abstracted atoms that are not rigid must not get the `atom => []atom` hypothesis.

## 4. History and contribution rules

### 4.1 History
- `git log --grep` for "temporal quant", "\EE" (fork, all branches): empty. In a bare clone of upstream, grep of all messages for
  temporal quant / \EE / \AA / flexible quant / hidden variable / machine clos / auxiliary var / prophecy: empty as well.
- `-S'Tquant' -- src`: constructor present in the 2019 snapshot; later hits are visitors, encoders and refactorings
  (1938a78 ENABLED/\cdot front end 2020, 987e425 ENABLEDrules 2020, Encode/Type 2022, b8ddf62 SANY 2025).
- Fork branches: performance work (prep.ml, deque.ml, e_levels.ml, e_visit.ml), and eager-lovelace, research on Verus/TLA+
  refinement through SMT with no \EE in its commit messages. None is related. The performance branches cache levels
  and prep results: potential merge conflicts only.
- Precedent for the size of such a feature: ENABLED/\cdot started 2020-06 (1938a78, Filippidis) and its branch `updated_enabled_cdot`
  reached main by PR #148 on 2026-11-25. Over six years, followed by many soundness fixes.
- Recent soundness fixes (Oct-Dec 2026, mostly Kuppe) that dictate constraints on \EE:
  | commit | content | relevance |
  |---|---|---|
  | 4744c0f (#69) | instantiation does not distribute over WF/SF/ENABLED | \EE-intro computes F(exp): same trap |
  | 66cd77b (#320) | INSTANCE of modules with -+-> rejected | precedent: reject rather than approximate |
  | 76e8b91 (#309, #310) | atoms under a binder ignored the bound variable | atoms inside \EE bodies |
  | a0e1bd3 | full hashes for coalesced identifiers | collisions between \EE atoms |
  | d7d7247 (#338) | unsound boxing of sequents/operator applications | context of \EE-elimination |
  | 86c2b1f, 709add9, d71f5c1 (#355) | substitutivity analysis (e_substitutive.ml has a Tquant case l.89-92) | Leibniz congruence |

### 4.2 Contribution expectations
CONTRIBUTING.md: "engage maintainers early & often, be surgical in your changes, and write lots of tests"; "If you open a massive pull
request (PR) out of nowhere it is **very unlikely to be merged**". Open an issue first; tests first, ideally in a separate PR; split
changes; build and tests should pass on each commit. Language changes go through tlaplus/rfcs (not needed: \EE is already in TLA+).
Monthly community meeting is the recommended forum.
DEVELOPING.md: OCaml >= 4.08.1, stacked PRs unsupported, clean commit history, mandatory DCO (`git commit -s`), checked by CI.
`make fmt` formats only lsp/. Practice: bug test commit then fix commit, trailers `[Bug][Tests]`, `Related to GitHub issue #N`;
AI-assisted commits with Co-authored-by trailers are common in recent history (Claude, GPT, Grok), so assistance is not a barrier.
CI (.github/workflows/ci.yml): ubuntu-24.04, ubuntu-24.04-arm, macos; OCaml 5.5.2; `make test`; soundness report; library `*_proofs.tla`;
examples/ (minus BPConProof and VoteProof); proofs of tlaplus/examples, also with `--parser SANY`. sany-xsd.yml checks the schema.
Upstream since 2026-12-15 also runs soundness and regression tests with the SANY backend: a \EE feature must work with BOTH
parsers (sany.ml:760-768 converts $TemporalExists/$TemporalForall, unbounded, no tuples).
Active people since 2026-12-01 by commit count: Kuppe, Glondu, Merz, Petrauskas, Helwer; Doligez merged #363.

## 5. Upstream discussions
LIMITATION: github.com/api.github.com answer 403 for tlaplus/* in this session, so issues were NOT read. Issue content below
comes from WebSearch snippets or commit messages. An exhaustive issue search is missing (UNCERTAIN: "no tlapm issue on \EE").
Mailing-list texts were read (copies in notes/google-group/).

GitHub (titles from search results; bodies unread):
- https://github.com/tlaplus/tlaplus/issues/304 "Bogus error message when checking a specification with temporal existential
  quantification" (TLC; reported closed, enhancement).
- https://github.com/tlaplus/tlapm/issues/197 "Coalescing has issues with abstracting bound variables".
- #355, #320, #386 (binder/substitution soundness bugs). #860 of tlaplus/tlaplus is REACHABLE, not \EE.
- No tlapm issue/PR/RFC about \EE, hiding or machine closure surfaced.

Merz, on the list:
- Feb 2016 (correctness-of-refinement-mapping): "We expect TLAPS to be eventually able to prove such formulas but we first have to support
  standard first-order logic before we think about quantification." The formula, a history rule:
  `Init /\ [][Next]_v => \EE h : Init /\ h = h0 /\ [][Next /\ h' = f(h,v) /\ v' # v]_<<v,h>>`, with the side condition
  "h does not occur in Init, Next or h0 and that h' does not occur in f(h,v)" (h must also not occur in v).
- June 2018 (https://groups.google.com/g/tlaplus/c/IdPcWGdQ_Jw): "the TLC model checker does not support \EE or \AA (and TLAPS doesn't support
  them either at this point, but eventually should)."
- May 2021 (https://groups.google.com/g/tlaplus/c/q90qmp5OgUE): first claimed `[](\E x : F) => \EE x : []F` valid, then retracted:
  "it is valid if F is a state predicate, or somewhat more generally, if x does not occur in the scope of temporal operators".
  Counterexample to the general claim: F == x = v /\ \E y : [](x=y). "temporal quantifiers are really delicate!"
  Designer's caution: "x not in the scope of temporal operators" must include primes and actions; safest is F state-level.
- March 2022 (axiomatization-isabelle): "if you need history or prophecy variables in these reductions, TLAPS won't be able to help you at this point."
- Jan 2023 (pluscal-refinement): "no TLA+ verifier handles the \EE quantifier"; use INSTANCE with a mapping.
- Oct 2026, machine closure
  (https://groups.google.com/d/msgid/tlaplus/CABj%3DxUVOPq401185sHDHdbgkuZeagncnsTtw9265ZPVdE82MKA%40mail.gmail.com):
  "Because no tool supports reasoning about \EE and \AA, I don't see how to mechanically check machine closure of a formula."
  Then the basic rules, verbatim:
  ```
  (\EE-intro)  F(exp) => \EE x : F(x)           where exp is a state formula
  (\EE-elim)   F(y) => G |= (\EE x : F(x)) => G    where y is a fresh (state) variable
  ```
  "the introduction rule ... is notoriously incomplete because it only accounts for state-by-state witnesses"; completeness needs
  auxiliary-variable rules (Prophecy Made Simple; A Science of Concurrent Programs, ch. 7). He withdrew the second half of
  his first definition ("really nonsense"); the corrected one is: (S,L) machine closed iff S(x) <=> CF(x), CF built from S /\ L:
  ```
  H(x,h) == h = << x >> /\ [][x' # x /\ h' = Append(h,x')]_<<x,h>>
  CF(x)  == \EE hx : /\ H(x, hx)
                     /\ [](LET n == Len(hx)
                           IN \EE y, hy : /\ F(y) /\ H(y,hy)
                                          /\ [](\A i \in 1 .. Min(n, Len(hy)) : hy[i] = hx[i]))
  ```
  Here \EE sits under [], with a RIGID n captured from the current state. Any implementation must handle \EE nested in [] and in \A/LET.
  UNCERTAIN: under suffix semantics, F(y) here is evaluated on the suffix, while hx holds the full history; the
  formula needs an independent semantic check before use.
Lamport, Feb 2018 (https://groups.google.com/g/tlaplus/c/YOfjyLKimWA): TLC cannot handle \EE; checking it is "a computationally very difficult
  problem". His and Merz's \EE encodings of Until in these threads contain typos (Lamport's action lacks a leading []): do not reuse as is.
Kuppe/Merz/Konnov, "TLA+ Trifecta" (arXiv 2211.07216), conclusion: "support for proving liveness properties has only recently been added";
  \EE is not mentioned. Merz 2015: first-order temporal reasoning "has been on our list for too long already".
No statement by Doligez or Kuppe about \EE in TLAPS was found.

## 6. Observed behaviour today (upstream 342a744; files in scratchpad ee/)
VARIABLE y throughout.
| obligation | result |
|---|---|
| `(\EE x : [](x=y)) => (\EE x : [](x=y))` BY PTL | proved by ls4 (opaque atom) |
| same, bound variable renamed to z on one side, BY PTL | FAILS: atoms not identified modulo alpha (incomplete, sound) |
| `\EE x : [](x=y)` BY PTL | fails |
| `F => F` with F a \EE formula, OBVIOUS / Isa / Zenon / SMT | fails, "unsupported" in all three |
| WITNESS y on `\EE x : [](x=y)` | "this WITNESS step is applied to the following goal, which is not an existential formula" (p_simplify.ml:367-373) |
| PICK z : P from \EE | generates the RIGID goal `\E z : P`; the \EE hypothesis does not discharge it |
| ASSUME NEW VARIABLE x, [](x=y) PROVE \EE z : [](z=y), OBVIOUS | fails |
| `(\EE x : ...)'` (illegal TLA+) | internal error, assertion at e_levels.ml:502 |
False statements tried, none proved: `\EE x : FALSE`; `(\EE x:[](x=y)) => (\AA x:[](x=y))`; unboxed `\EE x : (x=y /\ y=0)` assumed, boxed version
as goal (PTL; no wrongful boxing); `y=1 => (F(y) <=> F(1))` with F(z) == \EE x : [](x=z) hidden; `\A n,m : (\EE x : [](x=n /\ n=0)) => (\EE x : [](x=m /\ m=0))`.
This is a small probe, not a soundness argument.

## 7. Consequences for the design
1. A \EE rule will be trusted OCaml. Follow the ENABLED precedent (pragma and dedicated prep pass) or extend WITNESS/PICK in p_simplify.ml.
   PICK is dangerous to overload silently: it must introduce NEW VARIABLE (Flex), never NEW CONSTANT, for \EE.
2. Side conditions to enforce for intro: witness level <= state, capture avoidance, substitution through ENABLED/WF/SF/\cdot/-+-> done
   semantically (as fixed for INSTANCE in #69) or rejected.
3. For elim: y fresh in F, G and all retained hypotheses. Whether premises come from the current behaviour or must be boxed
   depends on how tlapm interprets ASSUME; settle this explicitly (the unsound Rule* theorems in TLAPS.tla are the warning).
4. Auxiliary-variable rules (history, prophecy, stuttering) need syntactic side conditions, so cannot be expressed as ordinary schematic
   theorems without care. History has two published formulations; prophecy has none in any Isabelle theory.
5. Alpha-equivalence of \EE atoms in coalescing is a usability need (completeness).
6. Realistic upstream path: issue + community meeting, first PR = tests (parser, levels, stests), then intro, then elim, then
   auxiliary rules; all with both parsers.
