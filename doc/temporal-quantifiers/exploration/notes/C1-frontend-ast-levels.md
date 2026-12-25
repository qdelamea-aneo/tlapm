# C1 — How temporal quantifiers (`Tquant`) flow through the tlapm front end

Repo: `/home/user/tlapm`, commit `3d9a552eaa` (11 Dec 2026), unmodified. Experiments were run with a copy built from the
same sources (z3 5.5.0, zenon, ls4, ptl_to_trp; **no Isabelle**). Test files: `C1-tests/*.tla`.
Tags: **[RUN]** = observed by running tlapm; **[READ]** = from code reading only; **UNCERTAIN** = not settled.

## 0. Bottom line

* The *plumbing* exists and is mostly right: AST node, both parsers, printing, de Bruijn substitution, all visitors, level
  computation, INSTANCE, fingerprints. A `\EE`-bound variable is a proper `Flex` context entry; its prime is just
  `Apply (Internal Prime, [Ix n])`.
* There is **no deduction**: no rule or backend interprets `Tquant`. PTL turns a whole `\EE` formula into an opaque atom; SMT,
  Zenon, TH0 and Isabelle reject it.
* Soundness problems found: one specific to `\EE` that proves a false statement today (section 5.1, action-level operator
  arguments); one label-reference bug under `\EE` that yields a wrong formula (5.2); three pre-existing bugs not specific to `\EE`
  that prove false theorems, two of them down to `THEOREM FALSE` (5.3-5.5).
* Two traps for whoever writes the new rules: **naive substitution under ENABLED/WF/SF/\cdot** (6.1) and **`\EE` bodies that
  are not stuttering-invariant, which SANY accepts** (6.2).

## 1. Representation (`src/expr/e_t.ml`)

```ocaml
(* e_t.ml:77-78 *)   | Tquant of quantifier * hints * expr      (* `\EE` or `\AA` *)
(* e_t.ml:357-358 *) | Flex of hint                             (* declared variable *)
```
* `hints` = `string wrapped list` (`util.ml:12-13`). No bounds, no kinds, no domains: `\EE x \in S` is not representable
  (nor is it TLA+ syntax).
* Binding: `n` hints bind `n` consecutive de Bruijn indices. The **last** hint is `Ix 1`, the first is `Ix n` (hints are pushed
  left to right with `Deque.snoc`; lookup is `Deque.nth ~backwards:true cx (n-1)`).
* Primed variable: no separate index. `x'` is `Apply (Internal Prime, [Ix k])`, exactly as for a module VARIABLE.
* Context entry for the bound variable: `Flex v @@ v` in every visitor.
* Constructors: `From_hint.make_temporal_quantifier/exists/forall` (`e_t.ml:957-989`).
* `VARIABLE x, y` becomes `Flex` hyps in `M_t.hyps_of_modunit` (`m_t.ml:112-113`); `ASSUME NEW VARIABLE x` is parsed to `Flex`
  (`e_parser.ml:1354`). So "x bound by \EE", "module VARIABLE" and "NEW VARIABLE in a sequent" are the same kind of entry.
  `ASSUME NEW VARIABLE x, F(x) PROVE G` is therefore already a usable premise shape for an elimination rule. [RUN]
  `ASSUME NEW VARIABLE x, \A c : P(c) PROVE P(x)` is proved by SMT.
* Gap: `sequent_stats`/`number_of_hyp` etc. are fine. `bounds_of_variables` (`e_t.ml:470-474`) converts hints to *rigid* bounds
  of kind `State`; used only by `e_deref` (section 3.9). A `Quant` with kind `State` must never reach `E_levels`:
  `bounds_level` asserts `Constant` when a domain is present (`e_levels.ml`, `| _ -> assert false`).

## 2. Parsers

| | legacy (tlapm) parser | SANY XML path |
|---|---|---|
| Selection | **default** (`params.ml:61-70`: `TLAPM_PARSER_BACKEND` unset -> `Tlapm`) | `--parser sany` (`tlapm_args.ml:54-58, 215`) or env `TLAPM_PARSER_BACKEND=sany`; dispatch in `tlapm_lib.ml:599-617`; exactly one input file |
| `\EE`/`\AA` | tokens `alexer.mll:96`; rule `e_parser.ml:568-576`: `names <?> distinct`, then `Tquant (q, vs, e)` | `sany.ml` `TemporalExists/TemporalForAll -> convert_temporal_quantification` (`sany.ml:382-383, 758-770`); rejects bounded or tuple symbols; `Tquant (quant, bounds, convert_expression body)` |
| Level check | **none** | full SANY level check |
| Shadowing | accepts `\EE y` under `VARIABLE y` [RUN: Shadow.tla] (indices are right: innermost wins) | rejected: "Multiply-defined symbol" [RUN] |

Both paths produce *named* (`Opaque`) occurrences, which `E_anon` later resolves (`e_anon.ml:171-243`, `Flex` case at 223-228) by
`Deque.find ~backwards:true`, i.e. nearest binder. Correct.

`translate_syntax_tree.ml:890` is only the AST-to-s-expression translation used by parser tests; not on the proof path.

SANY facts [RUN, SANY 2.2, C1 experiments]:
* `ENABLED (\EE x : ...)`, `(\EE x : ...)'`, `[][\EE ...]_y`: level errors. Good.
* **Accepted**: `\EE x : x' = x+1`, `\EE x : x' = y' /\ y' # y`, and `P(y')` where `P(a) == \EE x : [](x = a)`.
  So SANY does *not* guarantee a stuttering-invariant body. See 5.1 and 6.2.

SANY-path limitations met: unnamed `INSTANCE M WITH c <- e` fails with `Operator "c" not found` even without `\EE` (AnZ.tla; the
named form works); subexpression references `P(y)!(e)` / `P(y)!lab(e)` fail with `Operator "LAMBDA" not found`.

On the legacy path, level errors surface as crashes, not messages: `(F(y))'` with `F` an `\EE` formula gives
`e_levels.ml:502 Assertion failed`; `ENABLED (\EE ...)` gives `e_levels.ml:529 Assertion failed` [RUN]. Sound, but ugly.

## 3. File by file

### 3.1 `e_visit.ml` — correct
All traversals push `Flex v @@ v`: `map` 313-315, `iter` 514-516, `foldmap` 855-860, `fold` 1162-1166, `map_rename` 1599-1603.
`collect_identifiers` counts the hints (1491). `collect_primed_vars` works **by name** (1547), so shadowed variables are merged;
its users (ENABLED axioms/rewrites) test disjointness, so merging is conservative. [READ]

### 3.2 `e_subst.ml` — correct, capture-avoiding
```ocaml
(* 55-56 *)   | Tquant (q, vs, e) -> Tquant (q, vs, app_expr (bumpn (List.length vs) s) e) @@ oe
(* 306-308 *) same in class map
```
**No function instantiates a `Tquant` body.** Nothing dedicated exists for `Quant` either; callers inline the idiom
(`normalize` for Lambda, `deref_inst`, WITNESS in `p_simplify.ml:317ff`):
```ocaml
let sub = List.fold_left ssnoc (shift 0) args in app_expr sub body     (* args in declaration order *)
```
This is index-correct for `Tquant` too. It is **not semantically correct** when the body has ENABLED/WF/SF/\cdot/-+-> (6.1).

Property hazard: `app_ix (Cons (op, _))` returns `op.core @@ n` (e_subst.ml:163), i.e. the substituted expression keeps the *properties of
the replaced index*, including a cached `exprlevel` and `isconst`. `compute_level` returns immediately on `has_level e`
(`e_levels.ml`, first test of `method expr`), so stale levels survive. Existing code calls `rm_expr_level` after substituting
(`prep.ml:1205`, `m_elab.ml:247,265`, `e_action.ml:411-414`). New rules must do the same. `rm_expr_level` inherits
`map_visible_hyp`, so it does **not** clean hidden hypotheses. A stale level 0 is dangerous: `box_commuter`/`dia_commuter`
(`action.ml`) drop `[]`/`<>` on level-0 expressions.

### 3.3 `e_levels.ml` — correct
```ocaml
(* 665-672 *) | Tquant (q, vs, e) -> ... Flex pushed, body visited ...
              let level_info = make_level_info_arity 3 0 in ...
(* 997 *)     | Flex _ -> make_level_info 1
```
* Bound variable: level 1. `x'`: level 2 (Prime asserts argument <= 1, line 502). `x''` and priming the quantifier: assertion.
* `\EE`/`\AA` formula: always level 3, even `\EE x : TRUE`. Conservative.
* `level_args` is empty. Fine: 3 is the maximum, so argument levels cannot raise it. Consequence: an operator parameter used only under
  `\EE` gets weight `false`.
* **No check that the body is a proper temporal formula** (6.2).

### 3.4 `e_constness.ml` — correct (conservative)
`Tquant _ -> false` (line 85); `Flex` occurrence -> false. Latent, not `\EE`-specific: `method hyp scx h = if has_const h then
(scx, h)` (198) returns a context without `h`, which would shift indices; hyps never carry the property today. Same shape in
`e_leibniz.ml:132` and `e_substitutive.ml:243`.

### 3.5 `e_substitutive.ml` (Leibniz test actually used) — **BUG for `\EE`**, see 5.1
```ocaml
(* 90-93 *) | Tquant (_, ls, _) ->
               let index = index + (List.length ls) in
               let s = (scope, index, r) in super#expr (s, cx) e
```
Index arithmetic is right; `scope` should be set to `false`.

### 3.6 `e_leibniz.ml` — dead information, wrong if revived
Only `Lambda` bumps the index (B); `Quant`, `Choose`, `Let`, `Tquant` do not, and `Sub/Tsub/Fair/ENABLED/UNCHANGED` are not treated as
non-Leibniz. The result (`is_leibniz`) is read only inside the module itself. Do not use it for new rules.

### 3.7 `e_eq.ml` (alpha-equivalence) — incomplete for `Tquant`, unsound for `Case` (5.3)
```ocaml
(* 45-46 *) | Tquant (q, us, e), Tquant (r, vs, f) -> q = r && us = vs && expr e f
```
`us = vs` compares names **and all properties, including source location**, so two textually identical `\EE x : F` written at
different places are unequal; different names always are. Every other binder ignores hints. Incompleteness only. Fix:
`List.length us = List.length vs`. `e_level_comparison.ml:287-296` has the same `rs = vs`.
Structural `=` on property lists (`Obj.t`) could in principle raise on functional values; not observed.

### 3.8 `e_fmt.ml` — correct
Lines 152-164 print `\EE x : body` as `Fu.Big` (parenthesised inside operators). Names are disambiguated against names already pushed
on the `Ctx`, but **not** against the `Deque` part of the context (index lookup in `fmt_apply` falls back to the bare `hyp_name`). When called
with `Ctx.dot`, as the coalescer does, a bound `x` and an outer `x` print identically. Harmless for display, not for hashing (5.5).

### 3.9 `e_deref.ml` (subexpression references) — partial, one wrong result
* `F!(e)` on `Tquant`: supported, by rewriting to `Quant` and substituting (345-348). [RUN] `P(y)!(y) <=> [](y = y)` proved.
* `F!@`: supported (384-385).
* `F!n` (`deref_num`): `Tquant` falls to "Expression has no subexpressions". SANY rejects it too, so correct.
* Labels under `\EE`: **broken** (5.2).

### 3.10 `e_elab.ml` — harmless
`non_temporal` (51-71) does not list `Tquant`; `\EE x : x = 1` is classed non-temporal, so `except_normalize` also runs.
That rewrite is equality-preserving. `let_normalize` goes through `app_expr`; fine.

### 3.11 `e_tla_norm.ml` — correct
`expand_leadsto/fairness/unchanged/action` use the generic map, hence rewrite inside `\EE` bodies with right indices.

### 3.12 `e_temporal_props.ml` (Now/Always) — sound, incomplete
`Tquant` hits the default `_ -> closure := false`, so a fact `\EE x : []F` is `Now`. If F is box-closed, both `\EE x : F` and
`\AA x : F` are closed under suffixes (argument: extend or cut the x-variant along the common prefix), so a rule could be added:
visit the body with the same polarity. Optional; not needed for soundness. `check_time_change` ignores `Flex` hyps; correct.

### 3.13 `e_action.ml` (ENABLED, \cdot) — correct for bound flexible variables
* `flex_to_fresh_opaque` turns a primed `Flex` into `Opaque "name#depth"`, **by name**. Two distinct variables of the same name inside one
  ENABLED would be conflated. SANY forbids shadowing within a module, and instantiation lambdifies *before* substituting, so I found no way
  to reach this. A new rule that puts a second `Flex` with an existing name in scope and later expands ENABLED **would** reach it: always
  freshen names.
* `enabled_rewriter`: `ENABLED (x' = t) --> TRUE` tests `Flex` in the hypothesis; valid for a bound variable. 
* `[RUN]` InstF.tla: `Sp == \EE h : ... WF_<<h,y>>(h' = y /\ y' = h)` instantiated with `y <- h` (an outer variable of the same name) gives
  `EnabledWrapper(LAMBDA y_1, h_1 : h_1_1 = h /\ y_1 = h_1 /\ ~(...))` with outer and bound `h` correctly separated.

### 3.14 `frontend/action.ml`
* `prime_commuter`: `Tquant -> assert false` (169). Correct: priming a temporal formula is illegal.
* `box_commuter` pushes `[]` through `\AA` (188); `dia_commuter` pushes `<>` through `\EE` (213). Both are valid equivalences:
  `[]\AA x : F <=> \AA x : []F`. Proof sketch: a suffix of an x-variant of s is an x-variant of a suffix of s, and an x-variant of a
  suffix extends to an x-variant of s by prepending the prefix. No stuttering-invariance of F needed. The result is unused today, because
  every first-order backend then rejects the `Tquant`.
* `eliminate_primes` replaces by name but is dead code.

### 3.15 `frontend/coalesce.ml`
* `compute_vars` shifts by the number of hints (255-257). Correct.
* `rename_with_loc` returns the *old* name for `Flex` (`(h, name)`, 154-158) but the new one for `Fresh`. So a `\EE` hint stays `x` while free
  variables print as `VARIABLE_x_`. By luck this keeps bound and free flexible variables apart in PTL atoms ([RUN] CapEE.tla: the false
  `E1 => E2` is correctly not proved). "Cleaning up" that inconsistency would introduce a capture bug.
* In the first-order path the body is visited with the context name `VARIABLE_x_`, so `x'` becomes the **free** symbol `x#prime`
  (`coalesce_primed_var`), and `[]F` inside a body is hashed by names. If a first-order backend is ever taught `\EE`, this path is unsafe.

### 3.16 `frontend/pltl.ml`
`Tquant` is not in the pass-through list, so the outermost `\EE`/`\AA` formula becomes one opaque atom hashed from its printed text.
Sound up to printing collisions (5.5). [RUN] `A => A`-style reasoning works; alpha-variants, `\EE x, z` vs `\EE x : \EE z`, and moving
a conjunct out of scope are not proved.

### 3.17 `src/module/*` (INSTANCE) — correct
`instantiate` (`m_elab.ml:567ff`): shift body; `lambdify_enabled_cdot` (expands WF/SF, lambdifies ENABLED and \cdot, forcing definition
expansion) **before** substitution; reject any `-+->` (`instantiated_actplus`); then `apply_subst` replaces `Constants`/`Variables` by
`app_modunits (scons e (shift 0))`. Bodies containing `\EE` are handled by the ordinary `bumpn`. This is the discipline of Specifying
Systems section 17.8, and exactly what `\EE`-introduction needs (6.1). I did not audit level checks on the substituted expressions.

### 3.18 Backends (front-end view only) [RUN Alpha.tla, BoxAA2.tla]
SMT: "Unsupported expression"; Zenon: "unsupported operator \AA or \EE"; Isabelle: raises `Unsupported` (`isabelle.ml:300-305`).
SMT fails **even when the `\EE` formula is only a visible hypothesis**; Zenon omits such a hypothesis and succeeds. So once a user has an
`\EE` fact in the context, SMT stops working on unrelated goals. Practical fix: drop or abstract `Tquant` hypotheses.
`fingerprints.ml:302-318` handles `Tquant` alpha-insensitively.

## 4. Correct / missing / buggy at a glance

| Item | Status |
|---|---|
| Binding, contexts, visitors, substitution | correct |
| Level of bound variable (1), prime (2), quantifier (3) | correct |
| Body well-formedness (stuttering) check | **missing** |
| Constness, time (Always) | conservative |
| Alpha-equivalence (`E_eq`, `LevelComparison`) | incomplete (name + location) |
| Substitutivity | **buggy** for action-level arguments |
| Instantiating a `Tquant` body | index-level idiom exists; no ENABLED-safe function |
| Label reference under `\EE` | **buggy** (wrong formula or crash) |
| INSTANCE, ENABLED lambdification | correct |
| PTL atom naming | bound/free `Flex` safe by luck; inner rigid binders collide |
| Any proof rule or proof step for `\EE`/`\AA` in `src/proof` | none (TAKE/WITNESS/PICK match only `Quant`) |

## 5. Unsound results

### 5.1 `\EE` counted as substitutive for action-level arguments — `\EE`-specific [RUN, both parsers]
```tla
VARIABLE y
Q(a) == \EE x : a = 1 /\ x = x
THEOREM ASSUME y' = 0, Q(y') PROVE Q(0)   BY SMT     \* proved; Q left hidden
```
(SubActS.tla; SANY accepts it.) False: take y = 1, 0, 0, ... Then `y' = 0`. `Q(y')` holds, because `\EE` may insert a stuttering step, giving
y = 1, 1, 0, ... whose first step has `y' = 1`. `Q(0)` is `\EE x : 0 = 1`, false. (Semantics: Specifying Systems 16.2.4, p. 315: "∃x : F is
defined to be true for a behavior σ iff F is true for some behavior τ such that σ ∼x τ", where ∼x allows adding/removing stuttering
steps.) Cause: 3.5. State-level arguments directly under `\EE` are fine (the first state is preserved).
**Fix**: `let s = (false, index, r)` in the `Tquant` case of `compute_substitutivity_array`. One line, slightly less complete.
Not known to give `FALSE` today, since nothing can prove `Q(y')`; it becomes exploitable as soon as `\EE` rules exist.

### 5.2 Label under `\EE` resolves to the wrong formula [RUN]
```tla
P(a) == \EE x : lab(x) :: \A c : [](x = c)
THEOREM P(y)!lab(y)          \* should denote \A c : [](y = c)
```
tlapm displays the obligation as `[](y = y)` (LabCap.tla), and it is proved from `y = y` by PTL (LabCap3.tla), while the intended formula is
false. Cause: `deref_label.reify_cx` (`e_deref.ml:443-445`, case `Some (cx, _)`) treats a `Flex`
binder as irrelevant and applies `shift (-1)`, so `x` slides onto `c`; `apply_largs` then instantiates the wrong `\A`. If the labelled body is not
a single-bound quantifier or LET: `Assertion failed` at `e_deref.ml:477` (LabOk.tla). Legacy parser only.
**Fix**: treat `Flex v` like `Fresh v` in `reify_cx`.

### 5.3 `E_eq` compares only the first arm of `CASE` — pre-existing, proves FALSE [RUN]
`e_eq.ml:100-107`, `Case`: `arms ((e,f)::is) ((g,h)::js) -> expr e g && expr f h` ignores `is`, `js`. The triviality check for facts cited in BY
(`prep.ml:811, 822`) uses it, so an unproved fact is accepted. CaseF.tla proves `THEOREM FALSE`. **Fix**: `&& arms is js`.
Relevant because any `\EE` rule that compares formulas will want `E_eq`.

### 5.4 `LevelComparison` captures bound names — pre-existing, proves FALSE [RUN]
LevF.tla: from the true `L == ASSUME NEW CONSTANT c PROVE \E x : x # c`, `BY L, LevelComparison` proves `\E x : x # x`, then `FALSE`.
The renaming map is keyed by names and accepts `c |-> x` where `x` is bound by the goal's own `\E`. For a `\EE`-bound target it happens to be
blocked: `Kvariable` is not an accepted target for a declared CONSTANT/STATE. That is also why `NEW STATE p` cannot be matched with a VARIABLE.
**Do not relax this** without fixing the capture, and do not base `\EE` rules on LevelComparison.

### 5.5 PTL atom collision through inner rigid binders — known class (tlapm issue #310), reachable with `\EE` specs [RUN, both parsers]
```tla
---- MODULE MQ ----  VARIABLE f  CONSTANT c
S1 == \EE h : \A x \in {1,2} : [](f[x] = c /\ h = h)
S2 == \EE h : \A x \in {1,2} : [](f[c] = x /\ h = h)
---- importing module ----  CONSTANT x   J == INSTANCE MQ WITH c <- x
THEOREM J!S1 <=> J!S2   BY PTL DEF J!S1, J!S2        \* proved; false for f = [i \in {1,2} |-> 1], x = 1
```
(CapEEQ2.tla; without `\EE`, CapPTL.tla and CapSMT.tla behave the same.) Instantiating a hidden-variable specification is the normal refinement
workflow, so this class matters more once `\EE` is used. The repo already tracks related cases (`test/soundness_tests/issue310_*`); whether
this exact PTL + INSTANCE variant is listed there was not checked exhaustively. **Fix**: print de Bruijn indices or unique salts for hashing.

## 6. What new rules must respect

### 6.1 Introduction `F(e) |- \EE x : F(x)`: no naive substitution
`app_expr` replaces `x` inside ENABLED, WF, SF, `\cdot` too. Example: `F == ENABLED (x' = 1 /\ y' = 2)`, witness `y`: naive result
`ENABLED (y' = 1 /\ y' = 2)` is FALSE while the correct one is TRUE. `WF_v(A)` contains `~ENABLED <<A>>_v`, so a wrongly FALSE ENABLED makes the fairness premise trivially true:
the error goes the unsound way. Required order, as INSTANCE
does: expand WF/SF, expand definitions hiding x, lambdify ENABLED and `\cdot`, reject `-+->`, then substitute, then `rm_expr_level`. Reuse
`Expr.Action.lambdify` via `lambdify_expr` (`m_elab.ml:220`) and `instantiated_actplus` (`m_elab.ml:507`). Other conditions:
* the witness must be a state function (level <= 1), checked with freshly computed levels, because `x'` becomes `e'`;
* hidden definitions cannot depend on the bound `x` except through arguments, so de Bruijn scoping covers those; an operator *applied to x*
  must be expanded if ENABLED may be inside it. `lambdify` does this expansion with `autouse`, or fails.
* Introduction itself needs no stuttering-invariance of F: the variant is the same behaviour with x changed pointwise.

### 6.2 Elimination `F(x) => G |- (\EE x : F(x)) => G`: stuttering-invariance of G and of the context
The witness behaviour equals s only up to stuttering. So G **and every non-valid context fact used in the premise** must be invariant under
stuttering, and must not contain x. Counterexample shape: context `y' = 0`, as in 5.1. tlapm contexts routinely contain raw actions, and SANY
accepts raw actions as `\EE` bodies, so this must be checked syntactically: constant or state level, `[]`/`<>` over such formulas,
`[][A]_v`, `<><<A>>_v`, WF, SF, Boolean connectives, rigid quantifiers with constant domains, nested `\EE`/`\AA`. Hidden operators and declared
TEMPORAL/ACTION identifiers need expansion or rejection. State-level facts are safe (first state preserved). Simplest sound first version:
allow only context facts that are `Always` and stuttering-invariant, or require the implication as a stand-alone theorem.

### 6.3 Freshness
Pick a fresh *name* as well as a fresh index for the eliminated variable: ENABLED lambdification, primed-variable coalescing and
printed-text hashing all key on names.

## 7. Suggested front-end patches (small)
1. `e_substitutive.ml`: scope false under `Tquant` (5.1).
2. `e_eq.ml`: all CASE arms (5.3); `Tquant` hints compared by length. Same length comparison in `e_level_comparison.ml`.
3. `e_deref.ml`: `Flex` in `reify_cx` (5.2).
4. New helper `instantiate_tquant` implementing 6.1, and a predicate `stuttering_invariant cx e` for 6.2.
5. Drop or abstract `Tquant` hypotheses for SMT.
6. LevelComparison capture (5.4) and name-based hashing (5.5): upstream bugs, separate reports.

## 8. Not covered / UNCERTAIN
* Isabelle was not available: its behaviour is from code plus the "unsupported operator" message only.
* Whether SANY's acceptance of raw-action `\EE` bodies is intended is not established.
* `src/proof`, `src/encode`, `src/type` and backends were only skimmed.
* 5.1 relies on the reading of σ ∼x τ given in the prose of p. 315 (adding/removing stuttering, then changing x).
