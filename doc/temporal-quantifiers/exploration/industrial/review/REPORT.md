# Review of the source changes of `claude/temporal-exists-exploration` (HEAD a035b512) against upstream 342a7440

Marks: [RUN] observed by running a command, [READ] from the code, [ARG] hand argument. Nothing here is [PROVED].
Binaries: `run-int` = branch, `run-main` = upstream with its own library. "Both parsers" = tlapm's and `--parser sany`.

## 0. Summary

1. **Four new soundness holes, all in the check that protects the pragma `ENABLEDrules`** (`src/module/m_elab.ml`, 889-1459). One proves `THEOREM FALSE`, three prove `x' = 1 => FALSE`. All obligations are proved, with both parsers, on the branch **and on upstream** [RUN]. The branch did not introduce them, but it did not find them either.
2. **One fix closes all four**: about 30 new lines, which use the provenance property that the branch already has (`Expr.Tquant.derived`), and which make about 560 lines of `m_elab.ml` dead. I built it in a scratch copy: all reproducers are refused, and the `ENABLEDrules` test, `InstEnB` and `EWD840.tla` (209 obligations) still prove [RUN]. The full suites were not run on it.
3. I found no soundness hole caused by the branch itself, and none in `e_tquant.ml`. The probes that failed to break it are in 1.3.
4. The main weakness of the code is structural: the notion "same value in all states" is written about ten times with different answers, and several predicates answer "harmless" for a case they do not know (fail-open).
5. For the target architecture: deriving rules in TLA+ modules and using them through `INSTANCE` works (example, both parsers [RUN]), with two constraints to settle **before** freezing the kernel (section 3): no `WF`/`SF` in the kernel formulas, and operator parameters restricted to constant operators.

**What I read.** Completely: `e_action.ml` (except the long comment at 1590-1640), `e_level_comparison.ml`, `e_substitutive.ml`, `e_levels.ml`, `coalesce.ml`, `action.ml`, `pltl.ml`, `symbol_commute.ml`, `e_tla_norm.ml`, and `e_tquant.ml` without its unit tests. Only the diff, with some context: `m_elab.ml` (plus 889-1660), `prep.ml`, `fingerprints.ml`, `fpfile.ml`, `p_gen.ml`, `p_anon.ml`, `m_t.ml`, `m_gen.ml`, `e_t.ml`, `e_deref.ml`, `e_anon.ml`, `e_eq.ml`, `e_temporal_props.ml`, `zenon.ml`, `isabelle.ml`, `thf.ml`, `ls4.ml`, `n_rewrite.ml`, `method.ml`. **Not reviewed**: the 345 new lines of documentation in `library/TLAPS.tla`.

## 1. Findings

### 1.1 SOUNDNESS

The rule: from `A => B` infer `ENABLED A => ENABLED B`. It is valid only if `A => B` was proved for every next state, that is without an assumption about the current step. `check_enabled_axioms_map` tries to track this through the proof, by level.

Reproducers are in `repro/` (named as future `_stest`), with all results in `repro/RESULTS.txt`.

| Id | Cause (`m_elab.ml`) | Reproducer | False theorem | Branch / upstream |
|---|---|---|---|---|
| S1 | `check_assumptions` (1297) looks only at `Fact`; the domain of `NEW c \in {x'}` is an assumption of level 2 too | `enabledrules_domain_stest` | `FALSE`, 19/19 | proved / proved, both parsers |
| S2 | the pragma is recognised by the name `"ENABLEDrules"` (1325, 1447). With `T == INSTANCE TLAPS`, `T!ENABLEDrules` has another name, the property is never assigned, and `prep.ml:1334` accepts when it is absent | `enabledrules_instance_name_stest` | `x' = 1 => FALSE`, 9/9 | proved / proved, both parsers |
| S2' | same, with a pragma defined by the user | `enabledrules_pragma_name_stest` | same, 9/9 | tlapm parser only (SANY drops the pragma) |
| S3 | levels of steps are stored in a map keyed by the step name; all unnamed steps `<2>` share one key, so the last one overwrites the others | `enabledrules_unnamed_steps_stest` | same, 11/11 | proved / proved, both parsers |
| S4 | after `SUFFICES`, the level of the remaining steps goes to a fresh reference that nobody reads (1191 and the following lines) | `enabledrules_suffices_stest`, `enabledrules_suffices_assume_stest` | same, 12/12 and 13/13 | proved / proved, both parsers |

Counter-models, by hand. S2-S4: any step with `x' = 1` satisfies the hypothesis and not `FALSE`. S1 needs none. In each proof exactly one step is wrong: for S1, lemma `L` says `ENABLED (x' # c) => ENABLED FALSE` for `c = x'`; its left side is TRUE and its right side FALSE.
Control: `enabledrules_control_stest` is S4 without the `SUFFICES`; both binaries refuse it.
S3 and S4 need `USE ONLY` to hide the assumption that the check would otherwise see.

**Fix** (`enabledrules-fix.patch`, built as `run-proto`). In `Prep.find_meth`, before the fingerprint is computed, assign to the obligation the verdict of:

> no assumption of the context, usable or hidden (a `Fact` without the property `derived`, or the domain of a bounded declaration), has a level above 1.

Why it is enough [ARG]: an assumption of level at most 1 depends on the current state only, so it still holds if the next state is replaced; a `derived` fact holds wherever the assumptions before it hold. So all facts hold for every next state. In `prep.ml:1334`, a missing property must mean refusal.
The pragma is then recognised by its method, not by a name; steps, `SUFFICES` and names no longer matter.
To finish: delete `m_elab.ml` 889-1459 (`hyps_level`, the pseudo-code, `check_enabled_axioms_map`, `check_enabled_axioms_usage`) and its call at 1556; the patch only disables the call. Rename the property (`enabledaxioms` is about `ENABLEDrules`). Change the fingerprint magic number, since wrong results may be stored. Run both suites.
Cost: a step under a *hidden* assumption of level 2 is now refused even if it does not use it. No example I ran is affected.

### 1.2 BUG and RISK

| Id | Where | Problem | Fix |
|---|---|---|---|
| R1 RISK | `e_substitutive.ml:194` `is_leibniz` | ends with `_ -> true`, also for a declared STATE/ACTION operator, while `coalesce.ml:538` says such an operator is not Leibniz. The two disagree. I could not exploit it: at module level only CONSTANT operators are declared, and theorems of an `INSTANCE` inside a proof cannot be cited [RUN, `p4/DeclOp`] | one function; list the cases; default `false` |
| R2 RISK | `coalesce.ml:541` `is_non_leibniz_operator` | `_ -> false`: a builtin such as `'` or `ENABLED` passed as an operator would count as Leibniz. Neither parser lets `Op <- '` through in `WITH` [RUN, `p1/OpArg1`]; not tried as an argument `F(')` | answer `true` for the modal builtins |
| R3 RISK | `e_action.ml:295`, 355 | `param_positions_fwd` defaults to `[||]`, and an operator whose positions are unknown is treated as harmless (`Free`) | tie the recursion inside a class or `let rec`; treat unknown as `Bnd` |
| R4 RISK | `e_action.ml:403` `positions_memo` | global mutable table keyed by the physical hypothesis, although the value also depends on the hypotheses before it; it is reset by a nested call to `normalize_wrappers`; lookup is linear | one table per run, keyed by context position |
| R5 RISK | `e_action.ml:2866-3090` `implication_to_enabled` | never called, but exported. It would be unsound if used: it ignores hidden definitions (`E_visit.collect_primed_vars`) and uses facts about the current step | delete, with `E_visit.collect_primed_vars`, whose only caller it is |
| R6 RISK | `e_levels.ml:510-522` | dependence of a level on a parameter is tracked by **name**; the branch patches one collision with `shadows`, a search of the whole context per parameter | track by position; until then, over-approximation is safe [ARG] |
| R7 RISK | `"#prime"` in `coalesce.ml:494`, `action.ml:73`, `zenon.ml:217`, `isabelle.ml:559`, `n_rewrite.ml:166,174` | five files must agree on one string, or a primed variable becomes free in a backend (this already happened) | one function `Primed.symbol`, used everywhere |
| R8 RISK | `m_elab.ml:212` `is_constant_module` | `_ -> (true, ...)` hides the kinds of unit that are not examined | list them |
| B1 BUG | `e_level_comparison.ml:268` | `bounds_cx cx2 bs` should be `cs`; harmless today because the lengths are compared too | one character |
| B2 BUG | `coalesce.ml:699-704`, `e_levels.ml` (`At`, `*Tuply`, `Irregular`), `e_level_comparison.ml:501` | `assert false` instead of a refusal: the user gets a stack trace. Crash only | `failwith` with a location |
| B3 BUG | dependencies, `INSTANCE` in `DEFINE` | a module instantiated only inside a proof is "unknown" with the tlapm parser, and stops with `Module "" unknown` with SANY [RUN, `p4/DeclOp`]; upstream too. Consequence: the tests `define_instance_*` are not tested with SANY | collect dependencies in proofs |
| B4 cost | `e_substitutive.ml:114-123`, and upstream `LET` expansion | a chain of 18 `LET t(i) == <<t(i-1), t(i-1)>>` takes 6 s on both versions; passing the operator to an `INSTANCE` takes 16.5 s on the branch, 8.5 s upstream [RUN once] | compute positions through the `LET`, without substituting |

### 1.3 Probes that did not break anything [RUN]

Pragmas for the rules through `T == INSTANCE TLAPS` (the shape is still checked, `p9`); operators passed as `LAMBDA`, or declared `NEW ACTION A(_)` and then replaced by `a'` (`p4`, `p6`; upstream proves one more step of `p4/DeclOp3` than the branch does); `WITNESS` with a primed body (`p2`); module-level `USE` of a state fact (`p5`).
By reading [ARG]: LevelComparison (sharing, capture, order of variables), the names of coalesced expressions, the polarity of nested sequents in PTL, `cited_time`, `unset_time`, and the conditions of the eight rules against their comments.

### 1.4 CLEANUP

- **Dead code.** `e_action.ml`: `expansion_of_action_operators` with `make_quantifier`, `apply_conj`, `shift_indices` (1226, 1251-1280, 1959-2185): the only use is in a comment. `action.ml`: `cook`, `adj`, `adjs`, `lookup_id`, `crypthash`, `eliminate_primes`, `coalesce_non_leibniz`, and a header (lines 1-18) that describes the old behavior. `coalesce.ml:428` `with_unique_identifiers = false`. `m_elab.ml:665-684`: a comment about removed code. `e_leibniz.ml`: used only from comments.
  The compiler does not report any of this: `src/dune` disables warnings 32 to 42.
- **Comments.** `e_level_comparison.ml` keeps the text of the visitor it was copied from, commented out after each case. In `e_levels.ml`, `check_arg_level` was inserted between the comment "The level property is stored..." and its class. Many comments tell the history of a bug; that belongs in the commit and the test.
- **Duplication.** `Coalesce.has_free_parameter` and `E_action.has_free_unknown` are the same function. `E_eq`, `E_level_comparison` and `E_tquant.eq` are three structural equalities; the first two had the same bug in `CASE`, fixed twice.
- `e_tquant.ml`: `check_assumptions` unfolds every assumption again although `make_view` holds it; `dump` repeats `check`; about 200 lines build refusal messages.
- `fpfile.ml:166`: the magic number looks like a date (20261227) later than the commit. Say that it is a counter.

## 2. Refactoring plan (independent steps, each with both suites green)

1. **Apply 1.1**, with the reproducers as tests. First, alone, and proposed upstream.
2. **Delete dead code** (1.4, R5). Enable warnings 26, 27, 32, 33 for the library, or file by file.
3. **Module `E_provenance`** (.mli: `derived`, `mark_derived`, `is_derived`, `assumptions : sequent -> assumption list`). Moved out of `E_tquant`; written so that domains of declarations are always returned with the assumptions. S1 is not the first place where they were forgotten (see the domain of `NEW c` in fix3a).
4. **Module `E_rigid`**, the only place that answers "same value in all states". Today: `Coalesce.is_rigid`, `Coalesce.has_free_parameter`, `E_action.has_free_unknown`, `E_action.is_state_level`, `lambdify_action_operators#rigid`, `drop_rigid_primes`, `next_state_only`, the `Constant`/`Unknown` cases of `prime_commuter`, `rigid` in `pltl.ml`, `E_constness`, `E_tquant.slevel`. They differ on purpose in one respect only, what may still be substituted, so make that an argument:
   `type use = Obligation | Before_instance of int` and
   `val is_rigid : use -> ctx -> expr -> bool`, `val is_state_level : use -> ctx -> expr -> bool`, `val is_leibniz : ctx -> expr -> bool` (R1, R2).
5. **Module `E_wrapper`** for the internal forms of ENABLED and `\cdot`: the type `wrapper`, `wrapper_of`, `wrapper_cx`, `wrapper_to_operator`, `is_clean`, `normalize`, and the reserved names. It is `e_action.ml` 148-667 plus lines of `e_t.ml`. Better still, give it a constructor of its own in the expression type, or at least of `Builtin`: nine files now compare strings. The fake parameter named `"_"` (`w_shifted`) then disappears.
6. **Split `e_action.ml`** (3176 lines): `E_wrapper`; `E_enabled_expand` (expansion, lambdification, quantifiers); `E_enabled_rules` (axioms, rewrites, rules).
7. **Module `Primed`** (R7) and **module `E_decl`** (identity of declarations: unique names, `may_refer_to`, the positions of LevelComparison).
8. **One structural equality** `E_eq.equal_with ~ident`, used by `E_eq`, LevelComparison and the translation of section 3. About 700 lines become 200.
9. **Levels by position** (R6). Last: many callers.

## 3. `e_tquant.ml` and the verified checker

**Must stay as OCaml translation**: `unfold` with its size limit (191-420), provenance, choice of facts by visibility, the internal ENABLED form, removal of `Parens`/`With`, and refusal of what the small syntax lacks. About 450 lines instead of 2550 before the unit tests.
**Can be verified and exported**: `slevel`, `si`, `wf`, `safepos`, `eq`, `splittings`, the four rules.

Proposed interface, all indices de Bruijn, no name with a meaning:

```ocaml
type level = Const | State | Action | Temporal
type tm =
  | Var of int                      (* binder or declaration *)
  | Rigid_op of int * tm list       (* interpreted symbol: same value in all states *)
  | Bind of int * int * tm list * tm (* rigid binder: symbol, arity, domains, body *)
  | Prime of tm | Enabled of tm | Cdot of tm * tm
  | Not of tm | And of tm list | Or of tm list | Imp of tm * tm | Iff of tm * tm
  | All of tm | Ex of tm            (* rigid quantifiers, no domain *)
  | Box of tm | Dia of tm | Box_act of tm * tm | Dia_act of tm * tm
  | EE of int * tm | AA of int * tm
type decl = Flexible | Parameter of level * int   (* arity *)
type hyp  = Decl of decl | Assumed of tm | Derived of tm | Derived_seq of seq
type obligation = { hyps : hyp list; goal : tm }
val check : rule -> obligation -> bool      (* exported by Isabelle *)
val translate : Expr.T.sequent -> (obligation, string) result   (* trusted *)
```

- **One table must be injective**: the symbol of `Rigid_op`/`Bind`. Two constructs with the same symbol would be equal for the checker. Build it from a serialisation, like `Coalesce.add_expr`, not from printed text.
- `translate` must send **every** hypothesis: assumptions as `Assumed`, hidden or not, and the domain of `NEW c \in S` as `Assumed (c \in S)`. An omitted assumption makes `check` accept too much, exactly as in S1. The type should make omission impossible (a total map over the context).
- `Derived` remains a trusted statement about the proof manager (`p_gen.ml`, `m_gen.ml`, `m_t.ml`): Isabelle cannot prove it. It should be a hypothesis of the soundness theorem, stated as such.
- WF and SF can be translated by their definitions; UNCHANGED too.
- An independent test: print `obligation` back to TLA+ and compare with `E_eq` after unfolding.
- Refusal messages: the exported function returns a Boolean. Keep a small unverified explainer that runs only after a refusal.

**Evidence on deriving rules in TLA+ modules** (`p10/`) [RUN, both parsers]:

- *It works*: `HistT.tla` states history for `VARIABLE v`, `CONSTANTS f(_), F(_,_,_)`; `UseH.tla` instantiates it with `v <- <<x, y>>` and reaches the formula the user wants (20/20).
- *Cost*: the update must be a **constant** operator of the old and new value of `v`. `F(a, b, h) == h + x` is refused by both parsers, as TLA+ requires (`UseBad.tla`). The user must write `F(<<x,y>>, <<x,y>>', h)` and then rewrite under `\EE`, about 15 lines of proof, where the present pragma EEHistory takes an arbitrary action in one line. ENABLED in the update is excluded.
- *No WF in kernel or library formulas*: instantiating `\EE k : k = 0 /\ WF_<<v,k>>(...)` gives an ENABLED in internal form, inside `\EE`, that neither PTL nor ExpandENABLED + PTL can connect to `WF_<<<<x,y>>,k>>(...)` (`UseS.tla`, T2 and T4 fail). The form `[]<><<k' = 1 - k>>_k` instantiates and proves (T3). So the stuttering axiom should state progress with `[]<>`, not with the WF of notes T4 §9.2-9.3.
- *Trust*: every use then goes through `INSTANCE` (`m_elab.ml`, `e_action.ml`), where most earlier holes were found. I would keep EEHistory, and perhaps EEProphecy, as derived forms in the **verified** checker (they are theorems of the kernel in Isabelle), next to the TLA+ versions: the trusted base does not grow and users keep one-line steps.

## 4. Test plan

**Tools** [RUN]: `ppx_inline_test`, `ounit2`, `alcotest` and `base_quickcheck` 0.17.1 (with its ppx) are installed in the switch. `qcheck` 0.91 is known to opam (dry run: 3 packages, not installed). `base_quickcheck` is not a declared dependency of tlapm; either library must be added `:with-test`.

**Unit tests.** Today `e_tquant.ml` has 34 and `e_temporal_props.ml` 15; `e_action`, `coalesce`, `pltl`, `e_level_comparison`, `e_substitutive`, `e_levels`, `fingerprints`, `m_elab` have none. First ones: a table of (expression, `use`) -> rigid / state-level / Leibniz for `E_rigid`; clean / not clean for wrappers; accept / refuse pairs for LevelComparison; distinct fingerprints for distinct declarations.

**Properties**, on random well-levelled expressions of depth at most 4 over 2 variables and 2 constants:
1. evaluation over a two-value universe and short lassos: `Action.process_obligation`, `Pltl.process_obligation`, `expand_action_operators` and `normalize_wrappers` do not turn an invalid obligation into a valid one. This is the most valuable test: it needs no backend and covers most past bugs;
2. instantiation: value of `I!D` = value of `D` in the substituted state (ENABLED, `\cdot`);
3. `is_rigid e` implies equal values in all states; `is_leibniz` likewise;
4. equality and coalesced names invariant under renaming of bound variables;
5. levels computed twice, or after `rm_expr_level`, agree (stale marks);
6. for the new checker: `translate` then print is equal to the unfolded input; old and new checker agree on the existing 136 reason tests, except on listed cases.

**Regression tests missing**: the six reproducers and the control of 1.1; `T!P` for **every** pragma P of TLAPS; `NEW c \in S` with an action-level `S` for every rule and pragma; unnamed steps, SUFFICES, PICK and TAKE around `ENABLEDrules`; `define_instance_*` in a form that SANY accepts.

## 5. Judgement per file

| File | Judgement |
|---|---|
| `e_tquant.ml` | **rewrite** as translation + verified checker; good as reference and oracle meanwhile |
| `e_action.ml` | **simplify**: split in three, delete ~450 dead lines; the comment on the meaning of wrappers (148-195) is the best part of the file |
| `m_elab.ml` | **simplify**: delete ~560 lines (1.1); keep the instance checks |
| `coalesce.ml` | **keep**; move rigidity and names out |
| `pltl.ml` | **keep**; the nested-sequent logic (40 lines in `hyp`) deserves its own function and tests |
| `action.ml` | **simplify**: half is dead |
| `e_level_comparison.ml` | **rewrite** on the shared equality (~150 lines) |
| `e_substitutive.ml` | **keep** the analysis; move `is_leibniz`; fix R1 |
| `e_levels.ml` | **keep**; levels by position later |
| `e_deref.ml`, `e_anon.ml`, `e_eq.ml`, `e_temporal_props.ml`, `e_t.ml` | **keep** |
| `fingerprints.ml`, `fpfile.ml` | **keep**; add unit tests |
| `prep.ml` | **keep**; fail closed at 1334 |
| `p_gen.ml`, `m_t.ml`, `m_gen.ml`, `p_anon.ml` | **keep**; provenance from `E_provenance` |
| `zenon.ml`, `isabelle.ml`, `thf.ml`, `n_rewrite.ml`, `ls4.ml` | **keep**, with `Primed` |
| `method.ml` | **simplify**: one kernel method with an argument |

## 6. What an upstream reviewer would object to first

1. **Size and mixture.** 37 files, +6200 lines: a new logic feature together with many independent soundness fixes. Send the fixes first, as separate pull requests, each with its false theorem: `ENABLEDrules` (1.1); variable capture by primed names in backends; times after `INSTANCE`; levels in `INSTANCE` (#213); LevelComparison by position; fingerprints of nested sequents; non-Leibniz operators (#355); instantiated ENABLED.
2. **3100 trusted lines** in `e_tquant.ml`, answered only by the verified checker.
3. **Inputs that are now refused** and used to pass: list them, with the message, in the release notes. Two names also disappear from `TLAPS.tla` (`EnabledWrapper`, `CdotWrapper`).
4. **Comments that tell the history of bugs**, and internal references ("design 1.4", "R1, Lemma C") that an outside reader cannot resolve.
5. **Few unit tests** for the most delicate module, `e_action.ml`.
