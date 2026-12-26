# The verified rule checker (deep layer)

Tags: [PROVED] by Isabelle2025/HOL in this session; [RUN] observed; [ARG] hand argument; [READ] from code or text.

## 1. Result

**A checker for the rules of `\EE` and `\AA` is defined in Isabelle, proved sound, and exported to OCaml** [PROVED, `checker_sound`]. No part was left out for lack of proof: there is no `sorry`, no axiom, no oracle.

**In the material I ran it on, it accepts every use of EEIntro, EEElim, AAIntro and AAElim that `e_tquant.ml` accepts, and no step of a soundness test that `e_tquant.ml` refuses** [RUN, section 5]. For this comparison I wrote a prototype of the translation and put it in a scratch copy of tlapm:

| Obligations of the four rules (default parser) | accepted by both | refused only by the new one | accepted only by the new one | refused by both |
|---|---|---|---|---|
| `examples/temporal_quantifiers` | 196 | 0 | 0 | 3 |
| `test/fast/temporal_quant` | 101 | 0 | 4 | 22 |
| 137 soundness tests `tquant_*` | 11 | 0 | 0 | 91 |
| `ind/kernel` (library and uses) | 136 | 0 | 2 | 0 |
| `ind/examples` (unfinished, state of today) | 29 | 0 | 0 | 0 |

- The two in the kernel are TRACE and INSERT, recognised in the real `AuxKernel.tla`; the four are true statements, listed in section 4. With `--parser sany`, on the first four rows: 442 accepted by both, 0 refused only by the new one [RUN].
- **What it refuses on purpose:** EEHistory, EEClock, EEPace, EEProphecy, that is 80 accepted uses in the first three rows. They become theorems of the TLA+ library.
- **What it gains:** witnesses may be state functions. `\EE h : H!Hist(<<x, m>>, h)` follows from `H!History` with AAElim in one step [RUN, `prototype/results/TupleTest.tla`], so the tuple modules `AuxHistoryT` and `AuxProphecyT` are no longer needed for this.

**What remains trusted:** the translation from tlapm's expressions (prototype: 238 lines), the marking of facts as derived, Isabelle's kernel and code generator, OCaml, and the argument that the values of TLA+ satisfy the assumptions of section 3. **Not done:** integration in tlapm (pragma for the two axioms, messages, removal of the old rules).

    ./check.sh                              # both sessions from scratch: 49 s with start-up [RUN]
    ./export.sh                             # writes src/expr/temporal_quantifiers/ee_checker.ml
    dune build @test/ocaml/runtest          # 46 tests, 0 failures [RUN]
    cd prototype && ./build.sh && ./compare.sh OUT File.tla ...

I made a second session, `TLA_EE_Checker` in `checker/`, on top of `TLA_EE` in the same ROOT, instead of one session: a change in the checker does not recheck the semantics.

## 2. How it works

**Syntax** (`Syntax.thy`, 16 constructors, de Bruijn indices). Variables and rigid identifiers are numbered separately.

| Term | Meaning |
|---|---|
| `TVar i`, `TRigid i` | variable; rigid bound identifier |
| `TParam l k p` | parameter `p` of level `l` (NEW STATE, ACTION, TEMPORAL); it cannot mention the `k` innermost variables |
| `TOp s es` | constant operator `s`: numbers, `+`, `\in`, tuples, IF, declared CONSTANT, ... No meaning is attached to `s` |
| `TBind s n ds e` | operator that binds `n` rigid identifiers in `e`: `\A`, `\E`, CHOOSE, functions, sets |
| `TBool`, `TEq`, `TNot`, `TAnd`, `TOr`, `TImp` | |
| `TPrime`, `TEnabled`, `TSquare A v` (`[A]_v`), `TBox`, `TEE` | |

`<>`, `\AA`, `#`, `<<A>>_v`, `<><<A>>_v`, WF, SF are abbreviations (`mk_dia`, ...).

**Meaning** (`Evaluation.thy`). `[[e]] xi sigma` is the value of `e` in the behavior `sigma`. As in TLA+, formulas and terms are the same thing; a formula holds if its value is TRUE. For each operator a theorem says that it denotes the operator of the semantic layer (`denotes_*`). For a body that is insensitive to stuttering, `TEE` is `\EE` of equation (49), whatever value the bound variable had before [PROVED, `denotes_EE`].

**Functions on terms, each with its theorem** [PROVED]:

| Function | Says | Theorem |
|---|---|---|
| `level` | 0 constant, 1 state, 2 action, 3 other | `level_sound`: a term of level n <= 2 depends on the first n states only |
| `si` | insensitive to stuttering | `si_sound` |
| `wf` | every `\EE` body is `si` | used by `lift_sound` |
| `lift`, `rlift` | the term seen from inside a binder | `lift_sound`, `rlift_sound` |
| `absent`, `unprimed` | `x`, or `x'`, does not occur | `absent_sound`, `unprimed_sound` |
| `replace` under `replaceable` | `F[e/x]` | `replace_sound` |
| `same` | equal up to the two sides of an equation | `same_sound` |

*Freshness is not a side condition.* "x does not occur in G" is expressed by "the conclusion of the fact is `lift G`".

*ENABLED.* `x` may be replaced by `e` under ENABLED if `x'` does not occur there, or if `e` is a variable `y` and `y'` does not occur there. This also covers WF and SF. Two bound variables may therefore have the same witness, except under ENABLED.

**Rules** (`Checker.thy`): `EEIntro es`, `EEIntroFrom es` (fact with hypotheses `[](x = e)`), `EEElim`, `AAIntro`, `AAElim es`, `TraceAxiom`, `InsertAxiom`. **The checker does not search:** the caller gives the witnesses `es`. `src/expr/temporal_quantifiers/ee_search.ml` (*untrusted*) finds them by matching.

A goal `A => G` or `~F` is read in all possible ways. Usable facts are closed under modus ponens, now in all rules. EEElim and AAIntro require that all assumptions, the hidden ones included, and the antecedents are insensitive.

## 3. The theorem

An obligation is a list of hypotheses and a goal. A hypothesis is `Assumed usable F` or `Derived Ps k Hs C`, which means `ASSUME Ps, NEW VARIABLE x1, ..., xk, Hs PROVE C`; for an ordinary fact, `k = 0`.

> **`checker_sound`** [PROVED]. If `check r (Obligation Gamma G)` is true, and every `Derived` fact of `Gamma` is true of **every** behavior that satisfies all the `Assumed` formulas of `Gamma`, then every behavior that satisfies all the `Assumed` formulas of `Gamma` satisfies `G`.

A `Derived` fact with `k` variables is true of a behavior `beta` if, whenever `beta` satisfies the `Ps`, each choice of values for the new variables in all states of `beta` that satisfies the `Hs` satisfies `C`.

**What this asks of tlapm:**
1. *Mark as `Derived` only what was proved from the assumptions of the obligation*, never an assumption, whatever its form. This is the invariant INV of `R1-semantics.md`. For a step `ASSUME NEW VARIABLE x, H PROVE C` it follows from the validity of the obligation of that step, if the assumptions are well-formed [PROVED, `proved_step_is_derived`]. That `p_gen.ml`, `m_gen.ml` and `m_t.ml` establish it for whole proofs, SUFFICES included, is [ARG], by R1.
2. *Send every assumption*, usable or not, and the domain of every `NEW c \in S`. To omit a derived fact is always safe; to omit an assumption is not.
3. *Translate faithfully*: same meaning, and different symbols for different constant operators.

**Assumptions on the values** (locale `standard_interpretation`): those of `Kernel_Axioms` (numbers, `+`, `-`, application, sequences are values); two tuples are equal iff their components are; IF; and `a \in Nat \ {0}` iff `a` is a positive number. Only TRACE and INSERT use them; the five rules hold for every interpretation [PROVED]. The assumptions are consistent [PROVED, by an interpretation in plain HOL]. That TLA+ satisfies them is [ARG].

## 4. Differences with `e_tquant.ml`

**Refused by the new checker, accepted today**

| Shape | Accepted uses in examples / fast tests / soundness tests | Cost |
|---|---|---|
| EEHistory | 19 / 18 / 0 | library `AuxHistory` with AAElim; the update must be a constant operator of `v`, `v'`, `h` |
| EEClock, EEPace | 13 + 2 / 7 + 11 / 1 | `AuxClock` |
| EEProphecy | 6 / 3 / 0 | `AuxPredict`, `AuxProphecy` |
| `\cdot` in a formula that the rule inspects | 0 | none observed. The semantic layer has only one direction of the substitution lemma. In an assumption, the prototype replaces it by an unknown formula: the variable-witness form and AAElim still work, the other rules refuse |
| the name of an `ASSUME NEW VARIABLE ... PROVE` inside a state predicate (`S /\ TRUE`) | 0 | none observed; SANY rejects it |

I know of no other shape [READ]; this is not proved. The conversion of proofs is described in `kernel/REPORT.md` sections 4 and 5; I did not convert any.

**Accepted by the new checker, refused today**
- State functions as direct witnesses in EEIntro and AAElim (2 of the 4 test cases in the table of section 1).
- Implications chained in AAElim, EEElim and AAIntro (1 case). `TLAPS.tla` lists this as a known limitation.
- A STATE, ACTION or TEMPORAL parameter in the body of the quantifier (outside ENABLED).
- The same witness for two bound variables, and a witness that occurs in the goal, outside ENABLED.
- The goal `(\EE a, b : ...) => TRUE` with an unsuitable fact (1 case): the goal TRUE is available from the pragma itself, which is defined as TRUE [ARG].

The checker also requires `wf` of the quantified goal or fact. The theorem does not need it; it is there because for an ill-formed formula `TEE` need not be the `\EE` of (49).

## 5. Evidence outside Isabelle

- **`test/ocaml/ee_checker_test.ml`** [RUN]: 46 obligations written by hand, 16 accepted and 30 refused. The refused ones include the shapes of 23 tests `tquant_*_stest`, among them `eeelim_action_goal`, `eeelim_action_assumption`, `eeelim_temporal_param`, `eeelim_lead_unavailable`, `eeintro_witness_in_body`, `eeintro_noninjective`, `eeintro_nonsi_body`, `eeintro_eq_self`, `aaintro_hyp_mentions_var`, `aaelim_noninjective`. Refusals are also tested with explicit wrong witnesses, so they do not rest on a failure of the search.
- **`compare.sh`** [RUN]: both checkers on the same obligation, one line per obligation, in `prototype/results/`. The other backends are stubs that fail, so these runs do not say whether the files still prove. The one test file whose first of several modules must be proved before the next is read (`LeadingFact_test`) was run with the real backends. One soundness test (`tquant_eeelim_enabled_lambda_prime`) is rejected by tlapm before any rule is tried. Both checkers use the same unfolding of definitions, so an error there would not show.
- **Time** [RUN]: at most 7 ms per obligation, 0.08 s for the 579 obligations of the first three rows (translation, search and check).

These runs test the translation; they do not verify it. An independent test (print the obligation back to TLA+) is still to be written.

## 6. For the next agent

- **Integration.** `prototype/translate.ml` is inserted in `e_tquant.ml` before its "Entry points" by `apply.py`. It needs from the old file only the unfolding and the view of the obligation (lines 1-500 and 1118-1290 roughly); `slevel`, `si`, `wf`, `safepos`, `eq` and the rules can go. Refusal messages can be computed from the exported functions (`si`, `wf`, `available`, `outside`, ...), without trust.
- **`nat`** is exported as `Zero_nat | Suc of nat`: indices are small, and the usual alternative would add a dependency on Zarith. Numerals are strings.
- **An assumption that cannot be translated** may be replaced by `TParam PTemporal` only if no fact with `k > 0` is sent. The prototype does this; otherwise requirement 1 of section 3 would be unjustified for an ill-formed assumption.
- **Proof traps.** `metis` and `rule` with an unknown formula loop; instantiate. `simp` sometimes unfolds `sigma o f` on one side only; use `simp only`. `tools/trace_checker.py Theory` shows the last step that was started when a build says only "Timeout".

| File | Lines | Content |
|---|---|---|
| `checker/Syntax.thy` | 335 | terms and the functions on them |
| `checker/Evaluation.thy` | 304 | meaning, levels, link with the semantic layer |
| `checker/Syntax_Soundness.thy` | 279 | `si`, `lift`, `denotes_EE` |
| `checker/Replace_Soundness.thy` | 428 | `absent`, `unprimed`, `replace`, `same` |
| `checker/Checker.thy` | 249 | obligations, rules, `check` |
| `checker/Checker_Soundness.thy` | 493 | one theorem per rule, `check_sound`, `proved_step_is_derived` |
| `checker/Closed_Formulas.thy` | 209 | TRACE and INSERT, `checker_sound`, consistency |
| `checker/Checker_Export.thy` | 41 | oracle check, export |
| `src/expr/temporal_quantifiers/` | | `ee_checker.ml` (generated), `ee_search.ml` (untrusted) |
| `prototype/` | | `translate.ml`, `apply.py`, `build.sh`, `compare.sh`, `results/` |

To review the statement one must read `Syntax.thy` (terms only), `Evaluation.thy` (`eval`), `Checker.thy` (`hyp`, `rule`) and the definitions at the start of `Checker_Soundness.thy`. The functions of the checker need no review for soundness.
