# Foundations: Isabelle proofs of what the verified checker still assumes

Branch `ee/ind-isa`, worktree `/home/user/wt/ind-isa`, directory `verified/temporal_quantifiers`
(sessions in `proofs/` and `zfc/`). Nothing in `src/` was changed. No statement and no exported function of the
existing theories was changed.

The labels: **proved** (Isabelle, no `sorry`, no axiomatization, oracle check in the build), **run** (a test that was
run), **read** (a comparison with the code by reading; nothing checks it mechanically), **not done**.

## 1. Result in short

1. **No wrong marking was found**, neither by the proof, nor by reading the code, nor by the probes (section 5).
   The marking of `Expr.Provenance` is right for every construct of the model.
2. The hypothesis `derived_facts_ok` of `checker_sound` is **proved** in the model, no longer assumed:
   if all generated obligations are accepted, all marks are right in all of them, and all theorems hold.
3. The condition of `ENABLEDrules` is **proved** sufficient, for `=>` and `<=>`, and necessary by a counterexample.
4. All rules of `ENABLEDrewrites` are **proved** as equalities of values, not only of truth.
5. The checker is **instantiated** in ZFC (`ZFC_in_HOL`), with functions as sets of pairs.
6. The remaining trust is the agreement between the model and the OCaml code (**read**, table in section 4) and the
   translation from OCaml expressions to the terms of the checker.

### Findings about tlapm that a user should know

- **An obligation can be switched off by an undocumented comment** (**run**). tlapm's own parser accepts
  `(*{_}*)` and `(*{suppress}*)` before `BY`, `OBVIOUS`, `USE`, `HAVE`, `TAKE`, `WITNESS` (the list is read in `p_parser.ml`; `BY` and `OBVIOUS` were run). Then
  `THEOREM FALSE (*{_}*) OBVIOUS` ends with "All 0 obligation proved" and code 0, in the normal run and with
  `--toolbox 0 0`. Only `--summary --verbose` counts it (read in `m_fmt.ml`). With `--parser sany` the comment has no
  effect and the obligation fails. This is old upstream behavior: `run-main` gives the same result, and the parser rule
  is in the oldest commit of the sources. It is not specific to `\EE`. Reproducers: `foundations/repro/S1.tla`, `S2.tla`.
  Recommendation: report it like an omitted proof, or remove it.
- **A missing or `OMITTED` proof is silent too** (**run**). `<1>1. FALSE` without proof, then `QED BY <1>1`, ends with
  "All 2 obligations proved", with both parsers. `--summary` lists the omitted proof. This is the documented role of
  `--summary`; it is written in `proofs/README.md`. Reproducer: `foundations/repro/S4.tla`.
- **A crash, not a soundness problem** (**run**). `BY J(y)!CT`, where `J(a) == INSTANCE K WITH c <- a` and `K` has an
  `ASSUME`, stops tlapm with "Invalid number of arguments" (`Expr.Levels: ARITY`) with its own parser. SANY's parser
  works. The upstream binaries `run-main` and `tlapm-baseline` do the same. Reproducer: `foundations/repro/R1.tla`.

## 2. What is proved

| Theory | Content | Main theorems |
|---|---|---|
| `proofs/Contexts` | contexts with declarations, assumptions, derived facts, visible and hidden; what a prover, PTL and the rule checker each establish | `prover_accepts`, `PTL_accepts`, `checker_accepts` |
| `proofs/Proof_Trees` | assertion with or without `ASSUME`/`PROVE`, `SUFFICES`, `PICK`, `DEFINE`, `USE`, `HIDE`, `QED`, citations and names of steps, times | `proof_sound`, `mark_of_alias_is_free` |
| `proofs/Proof_Steps` | `CASE`, `HAVE`, `TAKE`, `WITNESS`, `BY`, `BY ONLY`, as `P_simplify` reduces them | `By_Only_assertion` |
| `proofs/Modules` | axioms, theorems, definitions, module-level `USE`/`HIDE`, nested modules | `module_sound` |
| `proofs/Instance` | the model with the semantics of the checker | `checker_obligation_accepted` |
| `proofs/Times` | the rules of `compute_time`: a formula with time `Always` stays true, also under `\EE` and `\AA` | `always_sound` |
| `proofs/Enabled_Rules` | `holds_for_every_next_state` | `ENABLEDrules`, `ENABLEDrules_needs_condition` |
| `proofs/Enabled_Rewrites` | disjunction, `\E` with a state-level bound, `IF`, disjoint primed variables, state conjunct, state predicate, `x' = t`, `x' \in S`, `CASE` with its condition | `enabled_*`; `enabled_state_needs_boolean` and `enabled_case_needs_condition` show that the side conditions are needed |
| `proofs/Auxiliary_Library` | prophecy arrays and `StutterBefore`, directly from the semantics | `Prophecy_Array_exists`, `StutterBefore` |
| `proofs/Composition` | laws of `\cdot`, and a monotonicity rule with its condition | `cdot_assoc`, `cdot_disj`, `cdot_state`, `cdot_enabled`, `cdot_rule`, ... |
| `zfc/TLA_Values` | numbers, integers, `Nat`, functions, tuples, strings as sets | `checker_sound_ZFC`, `TRACE_ZFC`, `INSERT_ZFC`, `Trace_unfolded`, `Insert_unfolded` |

How the argument avoids a circle: an obligation is *accepted* if its goal holds provided the marks in its context are
right. `proof_sound` shows by induction on the proof that the marks are right, using only the obligations before.

Necessitation: PTL reads a fact with time `Always` as `[]F`. The model has these times, and `PTL_accepts` with
`proof_sound` shows that this is right: a formula gets this time only if it is closed under suffixes, or was proved
in a context whose assumptions are all closed. The mark "derived" plays no role for PTL.

Two hypotheses of `module_sound` are conditions on the module, not on the proof: axioms have level 0 (tlapm refuses
others) and computed times are right (`Times.always_sound`).

## 3. ZFC

- The version of the archive that matches Isabelle2025 is the GitHub mirror `mirror-afp-2025`; `ZFC_in_HOL` builds with it.
- The type `V` rests on the axioms of `ZFC_in_HOL` (an `axiomatization` in that entry). So these theorems depend on
  them. The other sessions use only the axioms of Isabelle/HOL. This is why `zfc` is a separate session, checked by
  `check_zfc.sh`.
- `TRACE` and `INSERT` are also stated unfolded, with sets and functions, as a TLA+ reader understands them.
- Choices that TLA+ leaves open: negative integers are pairs that are not numbers; a string is the tuple of the codes
  of its characters; `TRUE` and `FALSE` are the numbers 1 and 0. No theorem depends on them, but a formula such as
  `TRUE = 1` is true in this interpretation, and undetermined in TLA+. This does not weaken the result: `checker_sound` holds for every interpretation of the
  locale, and this one only shows that the intended meaning is among them.
- The operators that the checker does not know (`Name`) have any meaning `N`. The meaning of `CHOOSE`, sets of functions etc.
  is not defined there.

## 4. The gap between the model and the code

This is the table of `proofs/README.md`.

"Read" means that the function of the model was written from the code, clause by clause.

| Code | Model | Agreement |
|---|---|---|
| `P_gen.generate`, `gen_step` | `Proof_Trees.obligations` | read |
| `P_gen.prove_assertion` | `prove_assertion` | read |
| `P_gen.use_assertion` | `use_assertion` | read |
| `P_gen.assumed_facts`, the definition `List (Refs, _)` | `assumptions`, `Defn Step_Assumptions` | read |
| `USE f`: the obligation, and `is_alias` | `Use`, `use_fact`, `is_alias` | read; the exception for `is_alias` is not needed for soundness (`mark_of_alias_is_free`) |
| `P_gen.cited_time` | `cited_time`, `name_time` | read |
| `Forget`, `HIDE`, `USE DEF`, `BY ONLY` | `Show_Hide f`, for *any* function `f` | the model allows more than the code |
| `DEFINE` | `Define` | read |
| `Expr.Temporal_props.check_time_change` | `check_time_change` | read |
| `Expr.Temporal_props.compute_time` | hypothesis `well_timed`, `well_formed`; the rules are in `Times.always` | read. Not in the model: a nested `ASSUME ... PROVE`, and the constancy test `Expr.Constness`, for which `Times` uses level 0 |
| `P_simplify`: `CASE`, `HAVE`, `TAKE`, `WITNESS`, `BY` | `Proof_Steps`: an assertion or a `SUFFICES` | read. The computation of the new goal (`HAVE F` for a goal `F => G`) is not in the model; it needs no trust, because the step gets an obligation |
| `PICK` | `Pick`, without the obligation of its second step | read. The code generates this obligation with the proof `Omitted (Elsewhere _)` and never reports it; the theorem shows that it always holds |
| `M_gen.generate`: `THEOREM`, module-level `USE`, nested modules | `Modules.module_obligations`, `after` | read |
| `M_t.hyps_of_modunit`: `ASSUME`, `AXIOM` | `Axiom` | read |
| `M_elab.normalize`: an axiom has level 0 | hypothesis `rigid F` in `well_formed` | the level computed by `Expr.Levels` is trusted |
| `Expr.Subst`: `shift` | a formula is evaluated in the tail of the environment | for the terms of the checker this is the theorem `lifts_sound`; `Expr.Subst` is trusted |
| `EXTENDS`, `INSTANCE` (`M_flatten`, `M_elab`) | none: the model starts from the module without them | trusted. An `ASSUME` of an instantiated module becomes an assumption of its theorems (`localize_axioms`), hence no axiom that depends on a variable |
| Expansion of definitions, `Coalesce`, translation to the provers | none | trusted; the property tests in `test/ocaml` compare them with a semantics |
| `P_gen.set_expr` compares formulas by syntax | changes only what is usable | nothing to check |

## 5. Probes (run)

Binary `run-ind-ocaml`, both parsers, files in `foundations/tmp/probes`.

- P2 to P5: an action-level assumption is restated by a step, cited by a positional name (`<1>1!1`), obtained by
  `PICK`, or hidden in a `DEFINE`, and then used with `EEElim`. The rule is refused in all of them.
- P6: malformed, rejected by the parsers. It shows nothing.
- Q1 to Q7: a constant with an `ASSUME` is instantiated with a variable or a primed variable, and the assumption or the
  theorem is cited in a proof, in `USE`, at module level, and with PTL. Every false theorem has a failed obligation.
- P1 is not a defect: `BY I!CA` succeeds because an unproved theorem before it states the same formula.

## 6. How to check

```
verified/temporal_quantifiers/check.sh        # sessions TLA_EE, TLA_EE_Checker, TLA_EE_Proofs
verified/temporal_quantifiers/check_zfc.sh    # session TLA_EE_ZFC; AFP = directory of ZFC_in_HOL
verified/temporal_quantifiers/tools/trusted_statements.py [--short] [OUTPUT.md]
```

`trusted_statements.py` prints the definitions and theorems that a reviewer must read, without proofs. `--short` gives the
part about one obligation (56 statements, 276 lines); without it, everything (162 statements, 850 lines). Outputs:
`foundations/statements-short.md` and `foundations/statements.md`. It stops if a statement was renamed, or if a theory
contains an axiom or an unfinished proof.

Last builds (Isabelle2025, committed state, machine loaded): `TLA_EE_Checker` 1:54, `TLA_EE_Proofs` 1:19, `TLA_EE_ZFC` 2:38;
all finished without error; a dry run of `isabelle build` then finds all sessions up to date. `Main_Results.thy` and the end of `TLA_Values.thy` stop the build if a main theorem depends on an oracle.
The builds were done session by session with separate user directories, not with one run of `check.sh`; this script gives each session
180 s, which can be too short on a loaded machine (`TO=600 ./check.sh`).

## 7. Not done, and hand arguments that remain

- The agreement of the model with the OCaml code is by reading. No test compares them.
- `EXTENDS` and `INSTANCE` are not in the model; only read and probed.
- The computation of levels and constancy (`Expr.Levels`, `Expr.Constness`), substitution (`Expr.Subst`) and the
  expansion of definitions are trusted.
- `Times` does not cover a nested `ASSUME ... PROVE`, and uses level 0 where the code uses `Expr.Constness`.
- In `Enabled_Rewrites`, "no variable is primed in both conjuncts" is a semantic hypothesis; that `primed_variables`
  implies it is read, not proved. The same holds for "state predicate" and `E_rigid.is_state_level`.
- The axioms of `ENABLEDaxioms` are special cases of the proved equalities (read).
- `\cdot`: tlapm has only the expansion of the definition. The laws are proved in Isabelle; no rule was added to tlapm.
- `Auxiliary_Library` repeats the statements of the TLA+ library by hand; that they are the same is read. They were compared with the
  committed files of `ind-lib` at 18823235; the difference is that `v` is a state function without the bound variable here, and
  a variable bound by `\AA` there.
