# The rules for `\EE` and `\AA`: semantics, checker, proofs

tlapm accepts a step `BY ..., EEIntro` (or `EEElim`, `AAIntro`, `AAElim`, `EETrace`, `EEInsert`) if a small
checker accepts it. The checker is written in Isabelle/HOL, proved sound there, and exported to OCaml
(`src/expr/temporal_quantifiers/ee_checker.ml`). This directory contains the definitions and the proofs.

## What is proved

No theory contains `sorry` or an axiom of its own: `check.sh` searches the theories for them
(`tools/trusted_statements.py --check`; Isabelle itself accepts axioms), and the build fails if a main theorem depends on
an oracle.

| Session | Content | Main theorem |
|---|---|---|
| `TLA_EE` (this directory) | Behaviors, stuttering, temporal formulas; `\EE` is *defined* by equation (49) of *The Temporal Logic of Actions*. The four rules, and the two formulas TRACE and INSERT of `library/AuxKernel.tla`, are theorems. Counterexamples show that the side conditions are needed. | `Main_Theorems.kernel` |
| `TLA_EE_Checker` (`checker/`) | Formulas as a datatype, their meaning, the checker as a recursive function, its soundness. | `Closed_Formulas.checker_sound` |
| `TLA_EE_Proofs` (`proofs/`) | A model of proofs and of the obligations that tlapm generates: the marks "proved" of the facts are right. See `proofs/README.md`. | `Modules.module_sound` |
| `TLA_EE_ZFC` (`zfc/`) | The values of TLA+ as sets of ZFC: the assumptions of the other sessions on values hold for them. It uses the axioms of the entry `ZFC_in_HOL`. | `checker_sound_ZFC` |

An obligation of the checker is a list of hypotheses and a goal. A hypothesis is an *assumption*, usable or
hidden, or a *proved fact* `ASSUME Ps, NEW VARIABLE x1, ..., xk, Hs PROVE C`.

> **`checker_sound`.** If the checker accepts an obligation, and every proved fact is true of every behavior
> that satisfies all the assumptions, then every behavior that satisfies all the assumptions satisfies the goal.

The four rules hold for every interpretation of the constant operators. TRACE and INSERT use the locale
`standard_interpretation`: numbers, `+`, `-`, tuples, function application and IF have their usual meaning, and
a sequence of values is a value.

## What is trusted

- Isabelle: its kernel and its code generator. OCaml.
- `src/expr/temporal_quantifiers/ee_translate.ml`, the translation of an obligation of tlapm. It must send every
  assumption, mark as proved only what is marked so in the obligation, and keep the meaning of formulas. It is
  tested on random obligations (`test/ocaml/translation_test.ml`), not proved.
- The parts of tlapm that build the obligation: the parser, the expansion of modules, and the marks of
  `Expr.Provenance` (`proofs/README.md` compares the code with the model).

Not trusted: the search for witnesses (`ee_search.ml`) and the messages (`ee_explain.ml`, `ee_print.ml`). Their
result has no effect unless the checker accepts it.

`tools/trusted_statements.py [--short] [OUTPUT.md]` prints the definitions and statements that a reviewer must
read, without the proofs.

## To check

Isabelle2025 is searched in `$ISABELLE_HOME/bin` and in the `PATH`.

    ./check.sh                    the first three sessions (a few minutes)
    AFP=DIR ./check_zfc.sh        the last one; DIR contains the entry ZFC_in_HOL of the Archive of Formal Proofs
    ./export.sh --check           ee_checker.ml is what Isabelle generates (also: dune build @verified)
                                  without Isabelle, `dune test test/ocaml` compares digests of the theories and of the code
    ./export.sh                   write ee_checker.ml again, after a change of the checker

`tools/trace.py checker/Checker [SECONDS]` checks one theory step by step. When a build says only "Timeout", it shows the last
step that was started.

## The syntax of the checker

There are 16 constructors (`checker/Syntax.thy`). Variables and rigid bound identifiers are numbered separately,
from the innermost binder.

| Term | Meaning |
|---|---|
| `TVar i`, `TRigid i` | a variable; a rigid bound identifier |
| `TParam l k p` | parameter `p` of level `l` (`NEW STATE`, `ACTION`, `TEMPORAL`); it does not mention the `k` innermost variables |
| `TOp s es` | the constant operator `s`: a number, `+`, `\in`, a tuple, a declared `CONSTANT`, ... The rules attach no meaning to `s`. |
| `TBind s n ds e` | an operator that binds `n` rigid identifiers in `e`, with domains `ds`: `\A`, `\E`, `CHOOSE`, functions, sets |
| `TBool`, `TEq`, `TNot`, `TAnd`, `TOr`, `TImp` | as in TLA+ |
| `TPrime`, `TEnabled`, `TSquare A v`, `TBox`, `TEE` | `e'`, `ENABLED A`, `[A]_v`, `[]F`, `\EE x : F` |

`<>F`, `\AA`, `#`, `<<A>>_v`, `WF_v(A)` and `SF_v(A)` are abbreviations.

The conditions of the rules are functions on terms, each with a theorem in `checker/`: `level`, `si` (invariant under
stuttering), `replaceable` (when `F[e/x]` in the text has the meaning of the substitution), `same` (equal up to the
two sides of an equation), `regroup` (nests the conjunctions and the disjunctions of `F[e/x]` to the right, as in the facts).
