# C7 — tlaplus/tlapm issues & PRs, full API sweep (helper session, 2026-12-23)

Coverage: 385 items (#1–#395): 185 issues (77 open), 200 PRs (12 open, 170 merged). Bodies + comments + reviews downloaded and
keyword-searched; ~130 relevant items opened. Reproducers NOT run by the sweeper ("proves a false theorem" = the issue says so).
This file is the orchestrator's condensed transcription of the three report messages.

## Headline
- **No issue or PR discusses adding \EE/\AA.** No maintainer statement for or against, no roadmap entry. (PR #9, 2020: action.ml made
  to `assert false` on \AA/\EE under prime.) Nothing on hidden variables, prophecy, history variables, machine closure.
- **Atom identity in coalescing is the open blocker**: #310 (capture, soundness, open), #376 (argument order depends on declaration
  order, soundness, open — filed by qdelamea-aneo 2026-12-15), #197 (completeness, open). No fix PR. PR #354 (lemmy, open, tests only,
  updated 2026-12-23) is the acceptance corpus. lemmy 2026-12-07 cites arXiv 1409.3819 (coalescing paper): each coalesced symbol should
  have "a binding-aware expression and explicit parameters for its captured rigid variables"; "On main, TLAPM instead hashes the
  pretty-printed expression and builds the argument list separately. This is unsound."
- `elim_flex` / nested ASSUME-PROVE with NEW VARIABLE in backends: **never mentioned upstream** (bugs found there are unreported).
- CONTRIBUTING: a massive PR out of nowhere "is very unlikely to be merged"; issue first, by a human.

## Open items most relevant to \EE
| # | what |
|---|---|
| #310 | hashed print does not distinguish bound variable from constant of same name (capture). Suggested: alpha-aware print |
| #376 | coalesced symbol argument order depends on declaration order; proposed: order by first occurrence; print free vars as #1,#2 |
| #197 | coalescing vs bound variables (completeness); blocks quantified temporal hyps |
| #247 | renamed bound variables in temporal formulas not identified (alpha) |
| #75 | ENABLED formulas not coalesced for PTL (reported by Lamport) |
| #375 | printer crash on (F')(c) while hashing aborts module |
| #385 | named theorem shifts a later parameterised INSTANCE definition (M_elab.localize counts 1 hyp, adds 2) → false theorem. Fix: M_t.hyp_size. Blocks `I(x) == INSTANCE Inner` idiom |
| #387 | SMT n_flatten compare_expr: local vars compare equal; non-local by hypothesis NAME → repeated `NEW STATE x` proves false. Hits \EE elimination |
| #388 | LevelComparison ignores later CASE arms |
| #389 | ENABLEDrewrites drops ENABLED from CASE under negation |
| #386 | wrong variable for @ under quantifier |
| #102 | ENABLEDrules fails if any temporal-level hypothesis is in context (an \EE hyp is level 3) |
| #196 | better approximation of boxed contexts; box_closure has no Quant case |
| #320 | instantiation over -+-> (INSTANCE of module with -+-> is refused, PR #353) |
| #52 | TAKE bogus for chained \A / several identifiers |
| #156 | `F2(S)!vars` in subscript is a syntax error (parametrised refinement) |
| #298 | common operators in parent and instance are distinct symbols |
| #286 | INSTANCE/refinement-heavy specs scale poorly (qdelamea-aneo) |
| #213 | replace legacy parser by SANY (funded; CI runs regression tests with SANY since 2026-12-16); "limited capacity to fix bugs in the old parser" (lemmy 2026-12-22) |

## Recently fixed, relevant
- Time of assumptions (Nov 2026): #327 CASE, #328 HAVE, #331 PICK, #332 USE, #333 NEW bound, #346 box_closure, #350 bounded NEW ⇒ Now.
  Rule: an assumption gets `compute_time`; Always only if box-closed. Merz (#346): "we require the user to indicate which operators
  should be expanded" (rules must not expand definitions implicitly).
- #356/#358: [] and <> commute with \A/\E only for constant-level domains (12 stests).
- #355/#357: e_substitutive conservative; lemmy: "acceptable for now to sacrifice (some) completeness while fixing soundness".
- #69/#321: instantiation no longer distributes over WF/SF (expanded to ENABLED form first, SS 17.8). #353: INSTANCE with -+-> refused.
- #309/#314, #329, #339 (full MD5 names): coalescing argument collection/naming.
- PR #148 (merged 2026-11-26, 27 months): ENABLEDrules/ENABLEDrewrites. PR #9: ENABLEDaxioms/ExpandENABLED (tables keyed by NAME).
- PR #348: matching a cited sequent with one consistent renaming — template for a checked rule matching a sequent with fresh VARIABLE.
- PR #377: SANY import refuses ENABLED, \cdot, WF, SF under substitutions.

## Soundness harness
`test/soundness_tests/*_stest.tla`: passes only if an obligation is reported FAILED; runs `--toolbox 0 0 --nofp`. Trailer lines after
`====`: `flags:`, `known: <URL>` (test must STILL prove its false theorem), `sany-rejects: <message>`. Ten tests carry `known:` (eight
for #310). Recent tests embed a TLC counterexample (Init/Next/Check + CONFIG). CI runs soundness+regression with both parsers.

## Difficulties flagged
1. Name and argument list of atoms are computed separately: fix both (#310 + #376) together.
2. Alpha-aware keys help #247 but not #197's instantiation part (PTL cannot instantiate; maintainers agree tlapm should not prove those).
3. Fingerprints: lookups happen before coalescing; old wrong successes survive a fix. lemmy: "Users are expected to clear the
   fingerprint cache"; older practice: bump the magic number.
4. Name-keyed code meets two VARIABLEs of the same name: `name#prime` (coalesce), `v_prime` lookup (elim_flex), ENABLED tables, n_flatten.
5. coalesce.ml vars_visitor asserts no sequent occurs inside an expression.
6. New rules = trusted code. Merz (#263): soundness-critical additions "would have to be carefully validated, for example by
   justifying the proposed axioms through proofs in Isabelle/TLA+".
7. New syntax needs both parsers or a SANY change: prefer pragmas + existing syntax. SANY import rejects tuple \EE binders.

## Review / merge culture
- lemmy (Kuppe): most active author/merger. damiendoligez: detailed OCaml review, minimal diffs. muenchnerkindl (Merz): semantics/tests —
  the person to convince on \EE rules. Calvin-L: active reviewer. glondu: SANY. ahelwer: parser/process.
- One bug per PR, `*_stest.tla` + positive controls, tests first (ideally separate PR), Signed-off-by (DCO), rebase-and-merge.
- AI use is sensitive: unadopted policy (PR #264, closed unmerged): "Initial contact with the project must be made by a human. For each
  commit, any use of an LLM must be disclosed"; ahelwer closed LLM "text wall" issues; yet AI-co-authored commits are merged routinely;
  #286 (AI-assisted, disclosed, issue first) was well received.
- Timing: small soundness fixes merge in days; large branches take months to years (#148: 27 months; #275: 5 months).
- #362: users want stability; Merz open to a stable line + experimental branch (could suit \EE).
