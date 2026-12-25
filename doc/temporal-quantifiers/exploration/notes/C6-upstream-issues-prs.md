# C6 - Upstream tlaplus/tlapm issues and PRs relevant to \EE (sweep of 2026-12-23)

Provenance tags used throughout
- **[git]** first-hand: read in the fetched PR ref / commit message / diff / source. Quotes are verbatim.
- **[ws]** second-hand: WebSearch result summary of a GitHub page I could NOT open. Titles are reliable; wording is a search-engine paraphrase, NOT an exact quote; open/closed status may be stale.
- **[run]** reproduced here with /home/user/ee-work/tlapm-baseline/bin/tlapm (`--nofp`).

## 1. Method and coverage (read this first: the sweep is INCOMPLETE for issues)

- **github.com HTML was refused**: the session proxy answers 403 "GitHub access to this repository is not enabled for this session" for every issues/pulls page, .patch and .diff, contrary to the brief. I did not look for a way around it. `check_repo_access` says attaching with API access is refused for this session (`clone_dir_collision` with the fork qdelamea-aneo/tlapm) and that a NEW session could attach tlaplus/tlapm. That is the way to get real issue threads.
- **Git worked fully.** Remote `upstream` added to /home/user/tlapm; all `refs/pull/*/head` and branches fetched under `refs/remotes/upstream/{pr/N,*}`. No branch, source or commit changed.
- **PRs: 200/200 refs enumerated** (#1..#394), indexed in `C6-pr-index.tsv` (state inferred from git, author, dates, size, title/commit subjects). Inferred: 169 landed (56 merge, 39 squash, 64 rebase, 10 already in main), 3 partly landed, 28 not in main. **UNCERTAIN: git cannot distinguish "open" from "closed unmerged"**, and gives no PR title for rebase-merged PRs, no description, no review.
- Commit messages and `src/` diffs read in full for the main soundness/temporal commits (section 3); other PRs triaged by subject only.
- **Issues: NOT enumerated.** Non-PR numbers up to ~#395 leave at most ~195 issues. I know ~45 of them, from commit cross-references and ~35 GitHub-restricted WebSearches. **0 issue threads were read in full.** Maintainers' review comments: essentially not accessible.

**The local clone is behind.** Local main = 3d9a552 (2026-12-11); upstream/main = 342a744 (2026-12-18), 30 commits ahead: SANY importer fixes (incl. `NEW VARIABLE`, instantiated expressions, LET instances), soundness + regression suites now ALSO run in CI with the SANY backend, one Zenon fix (#345). None touches coalesce/pltl/action/levels.

## 2. Relevant items

| # | kind | title / subject | state (evidence) | date, author | relevance to \EE |
|---|---|---|---|---|---|
| 376 | issue | Unsound encoding of temporal formulas: argument order of coalesced symbols depends on declaration order | open [ws]; tests only in PR 354 | Dec 2026; likely reported by qdelamea-aneo (co-author of the tests) | coalesce.ml `IxSet` sorted by De Bruijn index: proves false lemmas, fails true ones |
| 354 | PR | Test operator and modal coalescing soundness; tests for #376 | not in main, updated 2026-12-23 [git] | Kuppe | 45 `known:` cases = map of what is still broken in coalescing |
| 310 | issue | 20-bit hash names; printed form does not distinguish bound variable from constant | hash part fixed (PR 339); **capture part NOT fixed**, 8 `known` tests on main [git] | Oct 2026, scottcochran | **directly exploitable with \EE, see 3.2** |
| 309 / 314 | issue / PR | False theorems about ENABLED, <>, \cdot under a binder | fixed 2026-11-10 [git] | Kuppe, Cochran | `vars_visitor` state bug in coalesce.ml |
| 197 | issue | Coalescing has issues with abstracting bound variables | open [ws], tests in 354 | Jan 2025 | quantified temporal/fairness hypotheses fail under PTL; workaround = hide the body behind a DEFINE |
| 75 | issue | ENABLED is not coalesced | open per third-party table [ws] | ? | background |
| 355 / 357 | issue / PR | Incorrect substitutivity analysis allows proving false temporal claims | fixes landed 2026-12-04 [git]; more `known` cases in 354 | Kuppe; found by ausimian | e_substitutive.ml: WF/SF/[A]_v/NEW ACTION args, scopes, stale levels |
| 356 / 358 | issue / PR | `[]` incorrectly commutes with quantification over a variable set | fixed 2026-12-02 [git] | Kuppe | action.ml `box_commuter`/`dia_commuter`; `Tquant` still commuted |
| 338 | issue | Known TLAPM soundness bugs (tracker) | open [ws]; temporal items fixed (346, 348, 350) | 2026-11-10 | tracker to consult before any temporal work |
| 346 | PR | Prevent unsound boxing of sequents and operator applications | landed 2026-12-01 [git] | Kuppe | `e_temporal_props.ml`: default is now "not closed" |
| 350 | PR | Prevent necessitation under bounded NEW assumptions | landed 2026-12-01 [git] | Kuppe | `check_time_change` |
| 327, 328, 331, 332, 333 | PRs | time of CASE / HAVE / PICK / USE facts, NEW bounds | landed 2026-11-04/05 [git] | Kuppe | every new step rule must compute its own time |
| 329 | PR | Keep the arguments of declared non-constant operators | landed 2026-11-04 [git] | Kuppe | needed for `NEW TEMPORAL F(_)` schemas |
| 348 | PR | Reject facts and bounded NEW in LevelComparison | landed 2026-12-01 [git] | Kuppe | schema instantiation |
| 388 | issue | LevelComparison ignores later CASE arms | open [ws] | 2026-12-16 | open unsoundness in schema instantiation |
| 69 / 321 | issue / PR | Instantiated fairness identified with fairness of instantiated action | fixed 2026-10-30 [git] | Kuppe, Merz | refinement of fair specs now goes through ENABLED |
| 320 / 353 | issue / PR | Instantiation distributes over -+-> | mitigated 2026-12-02 by rejecting [git] | Kuppe | precedent: "reject what we cannot treat" |
| **385** | issue | A named theorem shifts a later parameterized INSTANCE definition and proves a false theorem | **open, present in upstream/main source** [git][run] | 2026-12-16 | **blocks `I(x) == INSTANCE Inner` + `\EE x : I(x)!Spec`** |
| 250 | issue | Operator "EnabledWrapper" not found when instantiating a module with ENABLEDaxioms | workaround: EXTENDS TLAPS in the instantiating module [ws] | ? | hits refinement with fairness |
| 286 / 285 | issue / PR | tlapm scales poorly on INSTANCE/refinement-heavy specs / record folding | 285 landed 2026-09-17 [git]; 286 [ws] | Kuppe | cost of auxiliary-variable refinements |
| 375 | issue | "Cannot print this" on a primed defined operator applied to arguments, aborts the module | open [ws] | 2026-12-15 | printer = naming device of coalescing |
| 120 | issue | Variable renames in LAMBDA | [ws] | ? | primed LAMBDA arguments |
| 344 | PR | Prime a LAMBDA parameter only when in scope | landed 2026-11-24 [git] | Kuppe | prime normalization |
| 334 / 213 | PR / issue | Align TLAPM parser with SANY (reject bad INSTANCE levels, non-constant ASSUME) | landed 2026-11-07 [git]; 213 has a `known` test | Kuppe | level side conditions |
| 71, 188 / 189 | issues / PR | Levels of quantifier bounds ignored / formula levels | fixed 2024-12-30 [git] | Petrauskas | e_levels |
| 51, 201/202, 139, 235, 300, 304, 306 | issues/PRs | other soundness bugs (recursive functions, SMT, Booleans, exponent, CASE) | tests/fixes in main [git] | various | how soundness is treated |
| 9, 95, 148, 186, 222 | PRs | ENABLED and \cdot front end | 9 merged 2020-11-24; 148 merged 2026-11-25 [git] | Filippidis, Petrauskas, Kuppe | closest precedent for a large logical feature |
| 62, 135 | PRs | examples with WF; SimpleEventually | 62 not in main; 135 landed 2025-01-02 [git] | Petrauskas, Kuppe | liveness proof patterns |
| 275, 296, 341, 359, 364-384 | PRs | SANY as parser backend | landed Nov-Dec 2026; 373, 384 not in main [git] | Helwer, Glondu | second parser path to support |
| 264 | PR | CONTRIBUTING.md: LLM contribution policy | not in main [git]; closed May 2026 awaiting a TLA+-wide policy [ws] | Helwer | upstreaming an AI-assisted change |
| 272 | issue | Learnings AI+TLAPS (TLAiPS) | open [ws] | Kuppe? | lists "Liveness proofs" as future work |
| 362 | issue | Need for a more stable release | open [ws] | Dec 2026 | users weary of soundness churn |
| tlaplus#304 | issue | Bogus error message when checking a spec with temporal existential quantification | closed [ws] | - | TLC side: \EE unsupported |

## 3. Synthesis per topic

### 3.1 \EE / \AA, refinement with hiding, auxiliary variables, machine closure
- **No tlapm issue, PR, branch or commit about supporting \EE, \AA, machine closure, or auxiliary variables was found**, in 200 PR refs, the full commit history or the searches. No recorded maintainer position or roadmap entry. This is absence of evidence only for issues (not enumerated).
- todo.txt has only "Temporal reasoning" and, for STATE/ACTION/TEMPORAL declarations, "To be done by appropriate front ends." doc/web Unsupported_features: "ENABLED, \cdot (action composition), and many temporal operators are unsupported." (page last touched 2020).
- State of `Tquant` in source [git]: parsed (e_parser), imported from SANY (sany.ml), printed, substituted, visited (binder pushed as `Flex`), levelled, handled in t_synth, fingerprinted; Zenon and THF refuse it, ls4.ml prints "TLAPM does not handle yet temporal quantifiers". `prime_commuter` has `assert false` on it. No mention in proof steps: TAKE/WITNESS/PICK have no \EE/\AA case.
- [run] `(\EE y : [](y = x)) => (\EE y : [](y = x))` is proved BY PTL (opaque atom), fails with OBVIOUS; the alpha-variant with bound `z` FAILS BY PTL. (tests EE1)

### 3.2 Coalescing: the central weak spot, and already unsound with \EE
Mechanism (src/frontend/coalesce.ml): a modal/unknown subterm becomes `Opaque "h"+base32(md5(printed form))` applied to its free variables in De Bruijn order. The file says "to fix it to use Ix instead of variable names". PLTL's `coalesce_fol` sends every non-propositional node, hence every `Tquant`, to this.

**New finding [run], on the baseline, no \EE code added.** The capture bug of #310 also works for \EE and is accepted by SMT, Zenon, Isabelle AND LS4:

    VARIABLE k
    B(z,u) == [](\EE VARIABLE_k_ : <>((VARIABLE_k_ # z) /\ (u = u)))
    C(u)   == [](\EE VARIABLE_k_ : <>((VARIABLE_k_ # VARIABLE_k_) /\ (u = u)))
    THEOREM B(k,k) => C(k)          \* TRUE => FALSE, proved by all four

File: C6-EE9-capture-false-theorem.tla. Reading of the cause: `rename_with_loc` renames the hypothesis `Flex k` to `VARIABLE_k_`, but its Flex branch returns the OLD name for the binder, so an inner `\EE k` prints `k` and an outer VARIABLE k prints `VARIABLE_k_`. Same-named binders therefore do not collide (the plain `k` version fails on all backends, tested), but only by accident; a binder literally named `VARIABLE_k_` does. (The cause is my inference from the source; the false proof is observed.) "Fixing" that branch alone would make the ordinary `k` case unsound, as it is for `\E` ([run]: the `\E` analogue proves with plain names, = #310).

Fix history
- a0e1bd37 (PR 339): "Use the full 128-bit MD5 digest instead of its 20-bit prefix [...] Existing fingerprint caches must be cleared".
- 76e8b910 (PR 314): "Terms abstracted under a binder ignored the bound variable, so tlapm proved false theorems."
- a797f74c: `canonicalize_lambda_names` in pltl.ml, alpha-renames **Lambda binders only**; the obvious place to extend to Tquant/Quant.
- #376 proposal [ws]: order arguments by first occurrence in a fixed traversal; possibly print free variables by position. A commit "Coalesce: order the arguments of a coalesced formula by occurrence" (06c1c51, 2026-12-15) is mentioned; not in any upstream branch/PR ref I fetched.
- PR 354 (tests only) `known:` counts: 26 for #310, 6 for #355, 6 for #376, 3 for #197, 3 "Coalescing a declared STATE/ACTION/TEMPORAL operator drops the quantified argument a.", 1 "PTL omits the rigidity hypothesis for the coalesced equality".

### 3.3 Now/Always, necessitation, step times
- d7d7247b (PR 346): "PTL wraps facts classified as Always in []. Inferring closure from a sequent's conclusion or an application's arguments alone can turn a fact that holds in the current state into an invariant. Treat nonconstant sequents with facts or bounded NEW declarations as Now [...] and decline to infer closure for applications without a closure rule."
- So `\EE x : []P` is now classified Now (safe, incomplete). A closure rule for Tquant in `e_temporal_props.ml` would have to be added and justified. ausimian#2 reports that the change lost valid proofs through closure-preserving definitions [ws].
- 78a4fe6a (PR 331): "for a temporal goal PICK c : c = x made c = x hold at all times, and tlapm proved the false \E c : [](c = x)." Same trap awaits an \EE-PICK. PR 327/328/332/333: same class for CASE, HAVE, USE, NEW bounds. Files: p_simplify.ml, pltl.ml `expand_domains`.
- f0757214 (PR 358): "Only commute [] through universal quantifiers and <> through existential quantifiers when every domain is constant-level." `[]` through `\AA` and `<>` through `\EE` are still commuted unconditionally in action.ml; semantics to be checked by the theory notes, no test covers them.

### 3.4 ENABLED, INSTANCE, substitution
- 4744c0f3 (PR 321): "Instantiation does not distribute over ENABLED, and hence not over WF and SF (Specifying Systems, Section 17.8). [...] tlapm now expands WF and SF to their definitions in terms of ENABLED". Consequence: any refinement of a fair spec needs an ENABLED proof under substitution. Downstream breakage: tlaplus/Examples#250, ArmoniK.Spec#64/#74 [ws].
- 66cd77b1 (PR 353): "That rewrite is not implemented, so an INSTANCE that would substitute without it is rejected." (m_elab.ml `instantiated_actplus`).
- PR 148 split ENABLEDaxioms / ENABLEDrules / ENABLEDrewrites. [ws] ArmoniK.Spec#74: since then a non-PTL step applying a declared non-constant operator (`NEW STATE F(_)`, `NEW TEMPORAL H(_)`) to a bound name outside a modality crashes the module with Not_found (hits TL_LeadsToExists, TL_LatticeRule...). NOT reproduced by me. Matters because \EE rules are naturally schemas over `NEW TEMPORAL F(_)`.
- **#385 confirmed.** m_t.ml `hyp_size` gives 2 for a named theorem; m_elab.ml `localize`, Theorem branch, advances `body_len + 1` (line 469 upstream). [run] an instancee `THEOREM Named == TRUE`, `P == v` with `I(v) == INSTANCE Inner` yields `I!P(v) == I!Named` instead of `== v`. Every module with a named theorem before a definition is affected ([ws] also any that EXTENDS TLAPS).
- [run] For parametric instances tlapm warns: "Instancing produces parametric theorems. Such theorems will be forcibly hidden and cannot be cited." So `I(x)!Thm` is unusable in an \EE proof. ausimian has an unsubmitted "Cite theorems of parametric instances" branch, flagged as moving a trust boundary [ws].

### 3.5 Schemas, substitutivity, LevelComparison
- PR 357 commits fix callee-array orientation, enclosing scopes, `Tsub`/`Fair`, declared non-constant operators, stale levels (1a93f7e5: `rm_expr_level` after normalization in prep.ml). `Tquant` in e_substitutive only bumps the index (no scope reset): NOT covered by any upstream test I saw.
- ff0d1440 (PR 348): LevelComparison "Skip cited sequents with either kind of premise", i.e. an ASSUME-FACT rule cannot be instantiated this way; facts must be moved into implications. #388 still open.

### 3.6 Parser paths
- Legacy parser is the default; SANY backend via `--parser SANY` or `TLAPM_PARSER_BACKEND=sany` (PR 275, 341). sany.ml already converts \EE/\AA ("these symbols are always unbound"). Since 2026-12-15/16 CI runs soundness and regression suites with BOTH parsers; b6f1f03a "Import NEW VARIABLE as a variable from SANY" is upstream only, not in the local clone. New tests must pass or carry an explicit SANY rejection marker. Direction: rfcs#16 "The future of parsing TLA+" [ws]; no decision found.

### 3.7 How soundness is tested
- `test/TOOLS/do_soundness_tests`: runs every `*_stest.tla` with `--toolbox 0 0 --nofp`; exit must be 0 and at least one obligation must be `failed` without being `proved`. Lines after the last `====`: `flags: ...`, `known: <URL>` (inverts the result: must still prove the false theorem). Run by `dune runtest` (PR 307), JUnit report in CI. Later versions embed a TLC counterexample + CONFIG.
- **Weakness**: one failing obligation makes a file pass, so put ONE false theorem per file.
- Regression tests: `test/fast/**/*_test.tla` with trailing `stderr:`/`nostderr:` expectations; positive "control" tests accompany each soundness fix. Inline `let%test` in e_temporal_props.ml. CI also checks examples, library proofs and tlaplus/Examples.

## 4. For the \EE project

**Difficulties to anticipate**
1. Coalescing is name-based; \EE atoms are capturable today (3.2) and not alpha-stable. Must be fixed BEFORE any \EE rule feeds PTL/FOL. Highest priority.
2. #376 argument order: \EE elimination/introduction adds declarations, exactly what triggers it.
3. #385 and uncitable parametric theorems: the canonical `\EE x : I(x)!Spec` idiom is broken at INSTANCE level.
4. Now/Always of the fact given by \EE-elimination (`NEW VARIABLE x, F(x)`): F must get `compute_time`, never the scope's time; and elimination under an Always scope needs a semantic argument.
5. Witness substitution into WF/SF/ENABLED/\cdot/-+->: must reuse lambdify-before-substitute, else #69 again. -+-> must be rejected.
6. Schemas over `NEW TEMPORAL F(_)` meet #355/#354 residues, the Not_found crash (UNCERTAIN) and LevelComparison restrictions. Built-in proof steps look safer than library axioms, but that is a judgement.
7. `[]`/`\AA` and `<>`/`\EE` commutation in action.ml: untested; review or disable.
8. Both parsers; fingerprints must be invalidated if naming changes (magic number / `--cleanfp`).

**What we can build on**
- `Tquant` plumbed through AST, both parsers, printer, substitution, visitors (as `Flex`), levels, fingerprints.
- `NEW VARIABLE` hypotheses; `compute_time`/`check_time_change` after the Nov-Dec 2026 hardening; conservative default.
- Lambdification of ENABLED/\cdot; WF/SF expansion under INSTANCE; ENABLEDrules/rewrites.
- `canonicalize_lambda_names` as template for alpha-canonical binders.
- Soundness harness with `known:`, 130+ existing false theorems, and PR 354's ~75 coalescing tests to import.

## 5. Review and merge culture
- CONTRIBUTING.md (verbatim): "engage maintainers early & often, be surgical in your changes, and write lots of tests"; "If you open a massive pull request (PR) out of nowhere it is **very unlikely to be merged**"; tests in a separate PR where possible; "having good existing test coverage of a changed area is a prerequisite"; language-level changes go to tlaplus/rfcs.
- Active committers since 2026-06 (non-merge commits): Kuppe 104, Glondu 73, Merz 6; Doligez, Petrauskas, Helwer little. Merz is the domain expert on fairness/ENABLED soundness (co-author of 4744c0f3) and in #362 explains the rush by soundness [ws]. **UNCERTAIN: review threads not readable**, so reviewer names and demands are inferred from trailers.
- Speed: small soundness fixes land in hours to days (358: same day; 346, 350: 1 day). Large features are slow: ENABLED/\cdot branch, first commits Dec 2020, PR 148 opened Aug 2024, merged Nov 2026 only after reproducing tests and fixing regressions; SANY backend, first commits Dec 2025, prototype PR 255 replaced by a squashed PR 275, merged Nov 2026 behind an off-by-default flag.
- Pattern to copy: (1) false-theorem tests marked `known`, (2) minimal src fix citing Specifying Systems by section, (3) remove `known`, add positive controls; `[Bug][Tests]`, sign-off line.
- AI assistance is commonplace on main and disclosed by model in trailers (Claude ~100, plus GPT, Grok). Draft policy (PR 264, not merged, verbatim): "initial contact with the project must be made by a human"; "All design-level work and discussion must be mediated by humans, not LLMs."; "LLM usage also must be disclosed and the precise model used identified." No policy text in CONTRIBUTING.md on main.
- Suggested order for upstreaming: (a) coalescing capture/alpha/order fixes with \EE tests, useful alone (#310, #376, #197); (b) #385; (c) issue or RFC on \EE rules opened by a human; (d) \EE behind an opt-in.

## 6. Not accessible / to redo with a proper GitHub session
Full issue list; threads of #376, #310, #197, #385, #338, #355, #75, #250, #286, #362, #272; reviews of PRs 148, 275, 321, 346, 353, 354; ausimian/tlapm#6 (plan for upstreaming eight fix branches, including coalescing `fix-coalesce-bound-vars`, and parametric theorem citation).
Third-party pointer [ws]: hiloopai/silmaril-lean PRs 5032 and 8978 treat \EE/\AA as behaviour hiding up to stuttering and claim instantiation distributes over \AA; unverified.
