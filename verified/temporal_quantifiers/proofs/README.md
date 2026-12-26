# A model of proofs, and what it says about tlapm

tlapm turns a proof into obligations, and sends each of them to a prover or to a proof rule.
In an obligation, a fact is either an assumption or a fact that was proved before (the mark of
`Expr.Provenance`), and it has a time: `Always` means that the PTL backend may read `F` as `[]F`.
The rules for `\EE` and `\AA` and the pragma `ENABLEDrules` rely on the first mark, PTL on the second.

The theories of this directory define proofs, contexts and the generation of obligations, and prove:

| Theorem | Statement |
|---|---|
| `Modules.module_sound` | If every generated obligation is accepted, every theorem holds, and all marks and times are right in every obligation. |
| `Contexts.prover_accepts`, `PTL_accepts`, `checker_accepts` | What "accepted" means for an ordinary prover, for PTL with its boxes, and for the rule checker. |
| `Instance.checker_obligation_accepted` | An obligation is accepted if the rule checker accepts a faithful translation of it. |
| `Enabled_Rules.ENABLEDrules` | The pragma is sound if every assumption, usable or hidden, has level at most 1. The condition is necessary. |
| `Enabled_Rewrites` | The rewriting rules of `ENABLEDrewrites` keep the value of the expression. |
| `Times.always_sound` | The rules of `compute_time` are right: a formula that gets the time `Always` stays true. |
| `Auxiliary_Library` | Arrays of predictions, and stuttering before a step, proved from the semantics. |
| `Composition` | Laws and a proof rule for `\cdot`. tlapm has only the expansion of its definition; these are candidates for a library. |

"Accepted" is the weakest useful property: *if the marks in the context are right*, the goal holds whenever
the assumptions and the axioms do. There is no circle: `proof_sound` shows by induction that the marks are right,
from the obligations that come before.

## The model and the code

"Read" means that the function of the model was written from the code, clause by clause. Nothing checks this
mechanically.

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
| `Expr.Subst`: `shift` | a formula is evaluated in the tail of the environment | for the terms of the checker this is the theorem `lifts_sound`, for well-formed formulas (`wf`: the bodies of `\EE` are invariant under stuttering). For another formula the row is wrong: `\EE y : z' # z` depends on the steps of the variables declared after it (`EE_action_depends_on_hidden`). The checker uses a fact that declares variables only if the assumptions are well formed, and for the back-ends such a formula is an atom. `Expr.Subst` is trusted |
| `EXTENDS`, `INSTANCE` (`M_flatten`, `M_elab`) | none: the model starts from the module without them | trusted. An `ASSUME` of an instantiated module becomes an assumption of its theorems (`localize_axioms`), hence no axiom that depends on a variable |
| Expansion of definitions, `Coalesce`, translation to the provers | none | trusted; the property tests in `test/ocaml` compare them with a semantics |
| `P_gen.set_expr` compares formulas by syntax | changes only what is usable | nothing to check |

## What the theorem does not say

- An `OMITTED` or missing proof gives an obligation that no prover checks. The theorem assumes that it holds. The option `--summary` lists these proofs; an ordinary run ends with "All ... obligations proved" and does not mention them.
- tlapm's own parser accepts two comments, `(*{_}*)` and `(*{suppress}*)`, before `BY`, `OBVIOUS`, `USE`, `HAVE`, `TAKE` and `WITNESS` (the Emacs mode writes the first one to disable a proof). The obligation is then not sent to a prover. tlapm prints a warning for each such proof and counts it as `OMITTED` in `--summary` and `--strict`. With `--parser sany` the comment has no effect, and the obligation is proved. The theorem assumes that the obligations of these proofs hold.
- With `--toolbox a b`, or for a module that is not on the command line, the proofs outside the range give no obligation. Their theorems are used as if they were proved.
