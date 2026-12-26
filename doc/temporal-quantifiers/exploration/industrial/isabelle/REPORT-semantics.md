# TLA with `\EE` in Isabelle/HOL: the semantic layer

Tags: [PROVED] checked by Isabelle2025/HOL in this session; [RUN] observed; [READ] from code or text; [ARG] hand argument.

## 1. Result

**The four kernel statements are theorems of Isabelle/HOL** [PROVED]: introduction, elimination with a context, TRACE and INSERT. `\EE` is *defined* by equation (49) of the TLA paper; nothing is postulated. The session is 8 theories, 2383 lines, about 12 s to check, 19 s with start-up [RUN].

    ./check.sh                      # checks everything
    tools/trace.py Theory [secs]    # finds the proof step that loops, when a build only says "Timeout"

- No `sorry`, no `axiomatization`, no `oracle` (text search) [RUN]. `Main_Theorems.thy` makes the build fail if a main theorem depends on an oracle; I checked that a `sorry` put in one lemma does trigger it [RUN].
- Every axiom that the session adds to `Main` was listed: 140, of which 136 are definitional equations and 4 come from one two-element datatype used in the counterexamples [RUN].

**Three facts that the next steps must take into account:**

1. **The introduction condition written in `kernel/REPORT.md` section 5 is too weak if read literally.** It restricts `x` under ENABLED only "if e is not a variable". With a *variable* witness `y` the rule is still wrong if `y'` occurs under the ENABLED: from the valid `~ENABLED (y' # y /\ y' = y)` one would get `\EE x : ~ENABLED (x' # x /\ y' = y)`, which is false in every behavior [PROVED, `ENABLED_intro_unsound`; `WF_intro_unsound` for the same error through WF]. Exact conditions are in section 4. The present tlapm requires `y` to be new and refuses this example with both parsers [RUN].
2. **`\EE x : F` is independent of `x` only if `F` is insensitive to stuttering.** With an action as body, `\EE x : F` can depend on `x` even when `x` does not occur in `F` [PROVED, `EE_action_depends_on_hidden`]. So a checker that decides "x is not free in C" by free variables must also require that every quantifier body inside `C` and `G` is insensitive.
3. **The eliminated body itself needs no condition.** In `C /\ F => G |- C /\ (\EE x : F) => G`, only `C` and `G` must be insensitive and free of `x` [PROVED, `EE_elim`].

## 2. Choice of the formalism

The proposal of the lead, **Isabelle/HOL with concrete states, is confirmed**. No argument against it survived.

| | Isabelle/HOL | Isabelle/TLA+ | TLA+ (constant level) | Rocq, Lean |
|---|---|---|---|---|
| Proof effort | low: done, 2383 lines with explanations | high: untyped, so `\in` side conditions everywhere; no tuned automation for functions on Nat [ARG] | medium to high: SMT handles steps, not the inductions on behaviors [ARG] | comparable to HOL [ARG] |
| Soundness proof of a checker | natural: datatypes, recursive functions | possible in principle, syntax must be coded as sets [ARG] | same | natural |
| Export to OCaml | yes: a small checker with a recursive datatype was exported and compiled with OCaml 4.14.1 [RUN] | none: its theories contain no code generator setup [READ] | none | Rocq yes; Lean 4 none that is standard [ARG] |
| New tool for TLAPS | none for a developer: the build of tlapm already unpacks this same Isabelle2025 with the sources of HOL [READ, `deps/isabelle/dune.mk`]. The installed tlapm has only a minimal Isabelle without HOL, which is enough: users need the exported OCaml, not the proofs | none | none, but circular: tlapm would certify itself | a second proof assistant |
| Acceptance [ARG] | good, see below | best match to the letter of Merz's request | weak | weak |
| Values | any type that satisfies a stated locale | the values of TLA+ themselves | same | as HOL |

**On Merz's request** for justifications "through proofs in Isabelle/TLA+". Isabelle/TLA+ has no temporal logic [READ], so behaviors and formulas would have to be coded there as functions and sets before a rule could even be stated, and nothing could be exported. His own AFP entry with Grov defines TLA in Isabelle/**HOL**; it postulates `\EE` only because its states are abstract, and says that another state representation should allow the definition [READ, `State.thy`]. This session does that. His agreement is not known: ask him before presenting it as settled.

**The price: the universe of values.** The TLA+ universe is not a type of HOL. The theorems hold for *every* type of values that satisfies the assumptions of section 3. That they also hold for the values of TLA+ is a hand argument [ARG]: the proofs use only definitions by comprehension, induction on Nat and choice, which set theory has.
- INSERT needs only Nat, `+`, `-` (locale `tla_numbers`).
- TRACE needs in addition that a countable sequence of values is a value (locale `tla_values`). The assumption is **necessary**: TRACE implies it for every sequence without equal neighbours [PROVED, `TRACE_needs_sequences`]. It fails when the values are the natural numbers [PROVED, `no_tla_values_on_nat`].
- It is **satisfiable** in plain HOL: values = functions `nat => nat`, a sequence of them coded by the usual pairing [PROVED, `tla_values_satisfiable`]. No ZFC library is needed.

## 3. Definitions, in TLA+ terms

- A *state* is a function from variables to values (`'x => 'v`), a *behavior* a function from Nat to states. Variables are elements of a type, so "equal except on x" can be written.
- `\natural sigma` removes stuttering. It is the definition of *Specifying Systems* p. 316, except that the last state is repeated for ever if `sigma` stops. It satisfies the recursive equation of the TLA paper [PROVED, `collapse_equation`].
- `sigma \approx tau` is `\natural sigma = \natural tau`. **Second form**: a *slowdown* is a function from Nat *onto* Nat that never decreases; `sigma \approx tau` iff there are slowdowns `f`, `g` with `sigma o f = tau o g` [PROVED, `stut_eq_iff_slowdown`]. All later proofs use this form.
- Formulas are predicates on behaviors. `Init P` and `Step A` are a state predicate and an action read as formulas. State functions may have any type; `<<h, t, v>>` in a subscript is a HOL tuple, which changes exactly when a component changes.
- `insensitive F`: same truth value on stuttering-equivalent behaviors; equivalently, `F` holds of `sigma o f` iff it holds of `sigma`, for every slowdown `f` [PROVED].
- `independent X F`: the truth value does not depend on the values of the variables in the set `X`. It is the meaning of "does not occur in F".
- `\EE x : F` is (49), literally. `\AA x : F` is `~\EE x : ~F`.
- `subst x e F` is the *meaning* of `F[e/x]`: `F` evaluated after giving to `x`, in each state, the value of `e`. That replacing text computes it is proved operator by operator.

## 4. What is proved

Everything in this section is [PROVED].

**`\EE`, `\AA`.** Introduction, elimination, monotonicity, duality, insensitivity (for any body), independence of `x` (insensitive body), independence of other variables, commutation of two `\EE` (insensitive body), distribution over `\/` and over a conjunct without `x`. For an insensitive body `\EE x : F` is the strongest insensitive `x`-independent consequence of `F`; hence any quantifier with the same two rules is equivalent to it (`EE_unique`). The 2016 erratum of *Specifying Systems* defines the same quantifier for insensitive bodies (`EE_iff_erase`).

**Insensitivity from the parts.** Connectives, rigid quantifiers, state predicates, `[]`, `<>`, `[][A]_v`, `<><<A>>_v`, WF, SF, `\EE`, `\AA`. More generally `[]A` is insensitive if `A` allows every stuttering step. These lemmas are collected as `insens`; those on independence as `indep`.

**Introduction.** `F[e/x] => \EE x : F` holds **without any condition** when `F[e/x]` has its semantic meaning. All conditions come from computing it in the text:

| Under | Replacing `x` by `e` in the text is right |
|---|---|
| connectives, rigid quantifiers, primes, `[]`, `<>`, `[A]_v`, `<<A>>_v` | always (for rigid quantifiers, no capture) |
| `\EE y : F` | if `y` differs from `x` and does not occur in `e`, and `F` is insensitive (`subst_EE`) |
| `ENABLED A` | if `x'` does not occur in `A` (`subst_ENABLED_unprimed`), **or** if `e` is a variable `y` and `y'` does not occur in `A` (`subst_ENABLED_fresh`) |
| `WF_v(A)`, `SF_v(A)` | if `x` does not occur in `v`, `A`, **or** if `e` is a variable that does not occur in `v`, `A` (`subst_fairness_*`) |
| `A \cdot B` | only `A[e/x] \cdot B[e/x] => (A \cdot B)[e/x]` is proved: refuse `x` there |

The ENABLED condition is slightly weaker than the planned one: `x` may occur *unprimed* under ENABLED.

**TRACE and INSERT.** As in `AuxKernel.tla`, closed formulas with their `\AA`; the only hypotheses are that the variables are distinct, which binding guarantees in TLA+.

**Counterexamples**, as theorems:

| Theorem | What fails |
|---|---|
| `elim_unsound_for_action_goal` | elimination with an action as goal: `x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x,y>>` implies `y' = y`, but `\EE x` of it does not |
| `elim_unsound_for_action_context` | the same with the action `y' # y` in the context and the goal FALSE |
| `EE_action_depends_on_hidden` | fact 2 of section 1 |
| `printed_definition_wrong` | with the definition printed in *Specifying Systems* p. 316, `\EE x : [](x = 0)` is not valid, though its instance `[](0 = 0)` is. The printed formula is ill typed; the 2005 reading of it is used |
| `INSERT_without_premise_contradictory` | INSERT without `[](k \in Nat \ {0})` implies FALSE |
| `ENABLED_intro_unsound`, `WF_intro_unsound` | fact 1 of section 1 |

**Sanity check.** The statements of AuxHistory, AuxPredict and AuxStutter (`StutterAfter`) are also proved directly from the definition, without TRACE and INSERT (`Auxiliary_Variables.thy`), and for any state function in place of the variable `v`.

## 5. Not done

- Prophecy arrays and `StutterBefore` are not proved semantically. Arrays need functions on an arbitrary set `D` as values.
- `\cdot` has only the implication above; its insensitivity plays no role because it is an action.
- There is **no syntax**: nothing here says that a formula of tlapm denotes the right predicate. That is the deep embedding, and after it the OCaml translation, which stays trusted.
- Rigid constants are Isabelle parameters. A constant declared in a proof must become part of the interpretation in the deep embedding.
- No PDF: there is no LaTeX on this machine. The HTML version was stopped after 2 minutes.

## 6. For the agent of the deep embedding

- Prove by induction on the syntax that the syntactic test implies `insensitive` and `independent {x}`, with `insens` and `indep`, and that syntactic substitution denotes `subst x e` with the lemmas `subst_*`. Then `EE_intro`, `EE_elim`, `AA_intro`, `AA_elim`, `TRACE` and `INSERT` finish the proof.
- For a tuple of bound variables use `EE_set X F`, with `EE_set_EE_set`, `EE_set_elim`, `EE_set_iff_slowdown`, `independent_EE_set`.
- Name clashes to expect: `Trace`, `Insert` (constants, in the locales) and `var`, `X`, `Y` (datatype, `Counterexamples` only). Do not import `Counterexamples` or `Main_Theorems`.
- **Two traps.** (a) A hypothesis such as `!!i. N <= i ==> s i = s N` makes `simp` and `auto` loop. (b) `sigma |= F` is the application `F sigma`, so `rule` with an unknown `F` may loop: instantiate it, or use `validD`, `valid_ImpD`.
- **Environment.** Setting `ISABELLE_HOME_USER` alone has no effect: `etc/settings` of Isabelle2025 overwrites it, and results go to `/root/.isabelle` [RUN]. `check.sh` sets `USER_HOME=/home/user/isa/user`, which works.

## 7. Map

Import order: Behaviors, Formulas, Temporal_Quantifiers, then Substitution and Kernel_Axioms, then Counterexamples (both), Auxiliary_Variables (Kernel_Axioms only), Main_Theorems (all).

| Theory (lines) | Definitions | Main theorems |
|---|---|---|
| `Behaviors` (551) | `state`, `behavior`, `suffix`, `changes`, `stops_at`, `collapse`, `stut_eq`, `slowdown`, `cons` | `stut_refl`, `stut_sym`, `stut_trans`, `slowdownI`, `slowdown_comp`, `slowdown_step`, `slowdown_reaches`, `slowdown_crosses`, `slowdown_suffix`, `common_slowdown`, `collapse_slowdown`, `collapse_of_slowdown`, `stut_slowdown`, **`stut_eq_iff_slowdown`**, `stut_first`, `stut_suffix`, `collapse_equation` |
| `Formulas` (343) | `statefun`, `action`, `formula`, `satisfies`, `valid`, `TRUEt`, `FALSEt`, `Neg`, `Conj`, `Disj`, `Imp`, `Equiv`, `Rigid_All`, `Rigid_Ex`, `Init`, `Step`, `Always`, `Eventually`, `square`, `angle`, `Box_Act`, `Dia_Act`, `ENABLED`, `Compose`, `WF`, `SF`, `insensitive`, `equal_except`, `Equal_except`, `independent`, `independent_sf`, `independent_act` | `insensitive_iff_slowdown`, `insensitive_connectives`, `_quantifiers`, `_Init`, `_Always`, `_Eventually`, `_Always_Step`, `_Box_Act`, `_Dia_Act`, `_WF`, `_SF`; `independent_connectives`, `_quantifiers`, `_modalities`, `_square`, `_ENABLED`, `_Compose`, `_fairness`; `sat_Always`, `sat_Eventually`, `sat_Always_Init`, `sat_Always_Step`, `sat_Always_Eventually` |
| `Temporal_Quantifiers` (318) | `EE`, `AA`, `EE_set`, `erase` | `EE_intro_same`, **`EE_elim`**, `EE_mono`, `insensitive_EE`, `independent_EE`, `independent_EE_other`, `EE_strongest`, **`EE_unique`**, `EE_absorb`, `EE_set_EE_set`, `EE_EE`, `EE_commute`, `EE_Conj`, `EE_Disj`, `Neg_EE`, `Neg_AA`, `sat_AA`, `insensitive_AA`, `independent_AA`, `AA_elim_same`, **`AA_intro`**, `AA_valid`, `AA_mono`, `EE_iff_erase` |
| `Substitution` (241) | `assign`, `subst`, `subst_sf`, `subst_act` | **`EE_intro`**, `EE_intro_valid`, **`AA_elim`**, `EE_name`, `subst_connectives`, `subst_modalities`, `subst_square`, `subst_EE`, `subst_ENABLED_imp`, `subst_Compose_imp`, `subst_ENABLED_unprimed`, `subst_ENABLED_fresh`, `subst_fairness_unprimed`, `subst_fairness_fresh` |
| `Kernel_Axioms` (332) | locales `tla_numbers`, `tla_values`; `tla_numbers.Trace`, `tla_numbers.Insert`; `copies`; `seq_value`, `sv_num`, `sv_plus`, `sv_minus`, `sv_app` | `seq_values` (interpretation), `tla_values_satisfiable`, `no_tla_values_on_nat`, `sat_Trace`, `insensitive_Trace`, `tla_values.Trace_exists`, **`tla_values.TRACE`**, `tla_numbers.TRACE_needs_sequences`, `sat_Insert`, `insensitive_Insert`, `tla_numbers.Insert_exists`, **`tla_numbers.INSERT`** |
| `Counterexamples` (338) | `var` = `X`, `Y`; `beh`, `hidden_first`, `Y_unchanged`, `SS_similar`, `EE_printed`, `X_is_0`, `X_only`, `X_fair`, `X_fair_text` | the table of section 4; `tla_numbers.Insert_needs_premise` |
| `Auxiliary_Variables` (207) | `Hist`, `history_values`, `Possible`, `Predict`, `tla_numbers.After` | `History`, `Prediction`, `tla_numbers.StutterAfter` |
| `Main_Theorems` (53) | | `kernel` (the four statements for the concrete values `seq_value`), oracle check |

Sources: the AFP entries TLA (Grov, Merz) and Stuttering_Equivalence (Merz) were read and are credited in `Behaviors.thy`; no proof text was copied.
