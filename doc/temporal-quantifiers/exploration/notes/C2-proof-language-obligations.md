# C2 - Proof language, obligation generation, Now/Always, and what `\EE`/`\AA` need

Scope: `src/proof/*`, `src/expr/e_temporal_props.ml`, `src/module/m_gen.ml`, `m_elab.ml`, the time-related part of the frontends.
Line numbers: `/home/user/tlapm`, HEAD 3d9a552. Paths are relative to `/home/user/tlapm/src` unless stated.
Tags: **[TESTED]** = run with a tlapm built from an unmodified copy of HEAD (zenon, z3, ls4; Isabelle was NOT available).
**[READ]** = from the code. **[DERIVED]** = my own argument, not in a paper. **UNCERTAIN** = open.
Test modules: `/home/user/ee-work/repro-C2/`. Companion notes: C3 (backends, coalescing, ENABLED), T2 (theory of E1/E2).

## 0. What the designer must know

1. **HEAD proves `THEOREM FALSE` in SANY-clean modules, without `\EE`.** New here: the LS4 printer drops the `NEW` declarations of nested
   sequents (sec. 5.1, F1/F3). Independently of C3, also found: name capture in atoms (5.2, H1/R3). Both hit exactly the shapes `\EE` proofs use.
2. `Now`/`Always` is sound for `\EE` elimination **as far as necessitation goes**: the picked fact gets `Always` iff its body is box-closed,
   else `Now`, exactly as constant `PICK` does today.
3. `Now`/`Always` does **not** cover a second condition that `\EE`-elimination and `\AA`-introduction need: every *assumption* in scope (and,
   for elimination, the goal) must be **stuttering-insensitive**. tlapm contexts and goals routinely contain bare actions. Without
   the check, `PICK` proves FALSE (sec. 6.3, premise of the exploit TESTED). Expression level (<= 3) is not a substitute.
4. The PICK elimination step is **trusted today** (`Omitted (Elsewhere _)`, no obligation). For `\EE` nothing downstream can catch an error,
   since no backend knows the rule. For constants, TAKE and WITNESS are checked by a backend; for `\EE`/`\AA` they cannot be.
5. `WITNESS` must not reuse the constant code path: textual substitution is wrong below ENABLED/WF/SF/\cdot/-+->, including when these
   are hidden inside a definition applied to the bound variable (`\EE x : Spec(x)`).
6. Syntax: SANY accepts `TAKE x`, `PICK x : F(x)` (x declared CONSTANT there) and rejects `WITNESS f` for a temporal goal. `ASSUME NEW VARIABLE x`
   and `SUFFICES ASSUME NEW VARIABLE x, F(x) PROVE G` work today in both parsers' grammars.

## 1. Semantics of a sequent: `Now` / `Always`

### 1.1 Data
`expr/e_t.ml:340-376`: hypotheses are `Fresh(hint,shape,kind,hdom)`, `FreshTuply`, `Flex hint`, `Defn(defn,wheredef,vis,export)`,
`Fact(expr,visibility,time)`; `wheredef = Builtin | Proof of time | User`; `time = Now | Always | NotSet`. `NotSet` is only the parser's
placeholder ("we need to wait for later normalization, in order to know if the terms are constants or not").

### 1.2 Meaning [DERIVED from the code; matches the slides below]
`H1,...,Hn |- G` is read at an arbitrary suffix s of an arbitrary behavior: *if every Hi holds at s, G holds at s*. It is **implication**
(`H => G`), not the rule "from |- H infer |- G". `ASSUME P PROVE Q` as a fact means `P => Q`. `Fact(e,_,Always)` additionally asserts
that e holds at **every later suffix** ([]e). `Now` asserts only e.
So `ASSUME x = 0 PROVE [](x = 0)` is not provable and must not be.

`time_flag` is the time of the *scope*: `Always` = "all assumptions in scope are []-closed, so whatever is proved may be boxed".

Documentation of the rule:
- `doc/presentations/2014-QM/tlapm.tex:466-505`, rule Nec: from `[]F1,...,[]Fn |- P` infer `[]F1,...,[]Fn |- []P`; the next frame, "careful about
  weakening !", crosses out the version with an extra unboxed hypothesis G.
- `doc/tutorial-CEA14/Basics.tla`, "BOXED vs NON-BOXED CONTEXT": "any formula F we want to use as an assumption this step, has to occur boxed".
- Tests: `test/soundness_tests/{have,case,use}_time_stest`, `new_bound_time_stest`, `step_time_new_bound_*_stest`, `pick_temporal_goal_stest`,
  `box_closure_*_stest`; unit tests in `expr/e_temporal_props.ml:121-188`.
No prose specification exists in the sources.

### 1.3 How a time is computed
`compute_time` (`e_temporal_props.ml:95-109`): constness visitor, expand UNCHANGED, `[A]_v`, fairness, `~>`, then `Always` iff `box_closure`.
`box_closure` (13-76) returns true when `e => []e` is valid, by polarity: constants; `[]_` in positive, `<>_` in negative position; /\, \/, =>, <=>, ~, lists; a
sequent only if it has no premise (59-67). `| _ -> closure := false` (69) covers everything else, hence:
- `Quant`: non-constant quantified formulas are `Now`, even `\E c : [](y = c)`. Sound, incomplete. [TESTED P2.tla, theorem C]
- `Tquant`: always `Now` (constness is `false`, `e_constness.ml:85`). Sound, incomplete.
- Defined operator, unexpanded, non-constant: `Now`.

`check_time_change ctx tm` (111-119): `Always` becomes `Now` if the context has a `Fact(_,_,Now)` or a `Fresh(_,_,_,Bounded _)`.
`Flex` and unbounded `Fresh` (any kind) leave it unchanged. That is right: the declared symbol is universally quantified and the rest of the context does not constrain it.

### 1.4 Table: which time each construct assigns
| Construct | Code | Time |
|---|---|---|
| module AXIOM/ASSUME, THEOREM as later fact | `m_t.ml:118-172`, `m_gen.ml:74-75` | `Always` (the statement is valid) |
| theorem scope | `m_gen.ml:42-46`, `m_elab.ml:1393` | `check_time_change psq.context Always` |
| hypotheses of any ASSUME | `e_anon.ml:245-251` | `compute_time` (replaces `NotSet`) |
| `Assert(sq,prf)`, subproof | `p_gen.ml:135-184` | hyps keep own time, scope flag = `check_time_change sq.context flag` (177) |
| `Assert`, later siblings | `p_gen.ml:186-211` | fact `<n>k` gets the **enclosing** flag |
| `SUFFICES sq`, its proof | 350-355 -> `use_assertion ~suffices:true` | fact sq, enclosing flag |
| `SUFFICES sq`, later siblings | 357-359 -> `prove_assertion ~suffices:true` | hyps added; flag via `check_time_change`; **the only step that changes the flag for siblings** |
| `USE f` / `BY f` | `p_gen.ml:297-323` | step/theorem name (`Ix n`): time of that entry; any other expression: scope flag, with an `Ob_support` obligation |
| `HAVE e` | `p_simplify.ml:192-222` -> SUFFICES | `compute_time e` |
| `CASE e` | 424-430 -> Assert | `compute_time e` |
| `TAKE` | 224-310 -> SUFFICES | only `Fresh`; bounded => `Now` |
| `WITNESS` | 311-423 -> SUFFICES | no hypothesis |
| `PICK bs : e` | 431-457 -> Assert `\E` + SUFFICES | `compute_time` of e in the context extended by bs (444) |
| `DEFINE` | `p_gen.ml:334-339` | no time (`User`) |

Facts are never re-timed when a scope becomes `Now`: earlier `Always` facts stay `Always`, new conclusions are `Now`.

### 1.5 What backends see
- LS4 only: `frontend/pltl.ml:79-91` `box_assumptions` replaces a **visible** `Fact(e,_,Always)` by `[]e`. `Now` facts go in unboxed. Before that,
  `expand_domains` (94-129) splits `NEW c \in S` into `NEW c` and the fact `c \in S`, `Always` only if c is `Constant` and S box-closed.
- FOL path (`frontend/action.ml:243-251`): the time is ignored; each fact is just true "now". Always implies now, so sound.
- Hidden facts are dropped by the printers. The time is in the fingerprint (`backend/fingerprints.ml:210-213`).

### 1.6 Why it is sound
Invariant: in a scope with flag `Always`, every assumption is []-closed. Then a conclusion proved at an arbitrary suffix holds at all later ones
(Nec), so tagging it `Always` is right. SUFFICES is covered because its two halves are judged under the same flag. No restriction of the
deduction principle beyond this exists or is needed **for the logic over one fixed behavior**. `\EE` changes the behavior: see 6.3.

## 2. TAKE / WITNESS / PICK today

Pipeline: `p_parser.ml:345-368` (PICK, TAKE, WITNESS) -> `p_anon.ml` (names to indices) -> **`p_simplify.ml` rewrites every derived step into Assert/SUFFICES** ->
`p_gen.ml` generates obligations (derived steps are a bug there, 360-368).

### 2.1 Constant quantifiers
**TAKE** (224-310). `strip` (227) exposes the goal (`expose_connective`, 469, unfolds definitions and pushes a prime one level) and matches **only** `Quant(Forall,...)` (231). Result:
`SUFFICES ASSUME NEW bs PROVE goal BY ONLY <the suffices>, gdom \subseteq dom`. The justification **is** an obligation sent to a prover.

**WITNESS** (311-423). `instantiate` matches **only** `Quant(Exists,...)` (317). Substitution at 359-360:
```
let e = Apply (Internal Builtin.Unprimable @@ e, [e]) @@ e in
let goal = app_expr (scons e (shift 0)) goal in
```
`Unprimable` marks e as rigid (bound constant c has c' = c). Again a prover checks `F(e) |- \E c : F(c)`. That check is the safety net: `\E c : [](c = y)` with
`WITNESS y` reduces the goal to `[](y = y)`, which is provable, and it is the justification obligation that fails. **[TESTED X1.tla]**

**PICK** (431-457). (i) `Assert(\E bs : e, prf)`; (ii) `SUFFICES ASSUME NEW bs, e PROVE goal` whose justification is
```
let sprf = Omitted (Elsewhere (Util.get_locus st)) @@ st in     (* line 448 *)
```
`Ob_omitted` obligations are filtered (`tlapm_lib.ml:407`) and `Elsewhere` is not even counted as omitted (`p_gen.ml:267-268`). **So E-elimination is a trusted step**, sound by
construction: the goal is shifted (447) so it cannot mention the new names.

### 2.2 The same steps on `\EE` / `\AA` **[TESTED W1-W3, T1, W4]**
| Situation | Result |
|---|---|
| parsing `\EE x, y : F`, `\AA` | fine (`e_parser.ml:565-576`), `Tquant(q, hints, e)`; also from SANY XML (`sany/sany.ml:756-770`) |
| `WITNESS f`, goal `\EE` | step fails: "Error: this WITNESS step is applied to the following goal, which is not an existential formula"; goal unchanged |
| `TAKE x`, goal `\AA` | step fails: "... which is not a universal formula" (280-287) |
| `PICK x : F(x)` with a fact `\EE x : F(x)` | builds the **rigid** `\E x : F(x)`; that obligation fails. Not silently wrong, but misleading |
| LS4 | the `\EE` formula is one opaque atom: `A => A` and `[]A => A` are proved. Alpha-variants and the `\EE`/`~\AA~` duality are not |
| Zenon, Isabelle | hypothesis omitted ("omitted temporal assumption"); goal unsupported |
| SMT | a single `\EE` hypothesis makes the whole obligation fail, even `x = x` |
| `ASSUME NEW VARIABLE x, F PROVE G` as theorem, step, SUFFICES | works, `Flex` |
| `TAKE NEW VARIABLE x` | parse error |
| `HAVE \EE x : F` | works in tlapm, fact is `Now` |

No crash and no unsound acceptance came from these step forms themselves.
Minor bug: after a failing TAKE the fallback sequent (`p_simplify.ml:300-305`) adds one hypothesis but does not shift `oldgoal`, so following messages show a goal with wrong indices
(`_2 = x`). Harmless, the step is already an error; to be fixed if this code is touched.

### 2.3 Declarations inside sequents
Parser `e_parser.ml:1350-1377`: `NEW VARIABLE x` -> `Flex x`; `[NEW] STATE|ACTION|TEMPORAL|CONSTANT s` -> `Fresh(s, shape, kind, Unbounded|Bounded)`; plain `NEW s` -> `Constant`. No bounded `NEW VARIABLE`.
These occur only in ASSUME lists. TAKE and PICK use `quantifier_boundeds`, which has no kind keyword.

**`--parser sany` differs**: `sany/sany.ml:1245`, `| NewVariable -> State`: `NEW VARIABLE x` becomes `Fresh(x,_,State,_)`, **not `Flex`** [READ]. Then `ENABLED (x' = 1)` is refused
(4.) and nested quantifications do not bind x'. An `\EE` implementation keyed on `Flex` would not work with this parser. Must be fixed (`Flex`). UNCERTAIN: not run (the SANY mode did not find the library in my build).

### 2.4 Levels and instantiation of theorem parameters
- Internally: the `kind` in `Fresh`; level via `E_levels.kind_to_level` (0..3).
- **There is no explicit instantiation**: `BY Thm` adds the sequent as a fact; a *backend* may instantiate its `NEW`s. FOL printers quantify all of them as plain first-order values and
  **drop the kind** (`zenon.ml:214-232`, `isabelle.ml:554-575`, `smtlib.ml:286-300`). SMT omits facts with an operator parameter (`is_sndord_fact`).
- **No code checks level-correctness of an instantiation.** Protection is indirect: modal formulas are coalesced into opaque symbols whose name contains the kind and name
  of the variable (`coalesce.ml:133-184`), so `[](c = 0)` and `[](x = 0)` cannot be unified. [TESTED I1.tla: `c' = c` does not yield `x' = x`; `ENABLED P <=> P` for STATE P does not
  yield `ENABLED (x' = 1) <=> (x' = 1)`; `c = 0 |- [](c = 0)` does not yield `x = 0 => [](x = 0)`.] Where the names coincide the protection is gone (5.2, 5.3).
- Level checks exist for ASSUME (must be constant), INSTANCE, and ENABLED machinery (assertions). Bare `[]A`: tlapm's own parser accepts `[](y' # y)` [TESTED], SANY rejects it.
- Subexpression references: `deref_inst` on `Tquant` (`e_deref.ml:344-347`) turns `(\EE x : F)!(e)` into F[e/x] textually, with no level check and with capture below ENABLED. It only builds a formula,
  so it is not unsound by itself, but **do not reuse it for WITNESS**.

## 3. Primes and ENABLED versus the declaration kind

| | `Flex x` | `Fresh State s` | `Fresh Action A` / `Temporal F` | `Fresh Constant c` |
|---|---|---|---|---|
| prime (`action.ml:152-172`) | kept | kept | illegal, level assertion | cancelled: c' = c |
| FOL symbol for prime | `x#prime`, declared together with x by printers | `s#prime`, only for a prime that occurs | - | - |
| in `ENABLED` | x' becomes a bound rigid variable | **refused** when primed: "A declared operator cannot be expanded" [TESTED Q1.tla] | refused | fine |
| `collect_vars` (`e_action.ml:1421`) | collected, by **name** | `found_hidden` => gives up | gives up | ignored |

Consequences: **the eigenvariable of `\EE`/`\AA` must be `Flex`**. `Fresh State` looks safe (UNCERTAIN) but is unusable (every WF/SF contains ENABLED). Constant kind would be unsound (x' = x).
In a *nested* sequent, `Flex x` is printed as independent universal quantifiers over x and x' - correct only if no modal atom depends on x (C3 "Defect 2").

## 4. Obligation-level model to imitate: ENABLEDrules
`m_elab.ml:912-1212` (`check_enabled_axioms_map`) walks the simplified proof tree, keeps a map from step names to assumption levels, and marks a leaf proof (`Expr.T.enabledaxioms`, `e_t.ml:1942`) when
something of level > 1 is usable; `prep.ml:1272-1278` then refuses; the mark is in the fingerprint (`fingerprints.ml:585`). It shows how a context-dependent side condition
can be computed on the tree and consumed per obligation. It classifies by *level*, which is too coarse for `\EE` (6.3).

## 5. Soundness defects already in HEAD that `\EE` would expose

### 5.1 LS4 ignores `NEW` in nested sequents: proves FALSE **[TESTED F1.tla, F3.tla; accepted by SANY]**
`backend/ls4.ml:479-505, 539-552`: a `Sequent` is printed as `(facts -> goal)`; `Fresh`/`Flex` print nothing. For a *fact* `ASSUME NEW c, P(c) PROVE Q(c)` (negative position) this
is an instance of the fact, so sound. For a sequent that is an **assumption of a fact** (positive position) `\A c : P(c)` is weakened to `P(c)`:
```
CONSTANT d
THEOREM NB  == ASSUME ASSUME NEW c PROVE c = d PROVE FALSE      \* valid
<1>1. {} = d OBVIOUS   <1>2. {{}} = d OBVIOUS   <1> QED BY <1>1, <1>2
THEOREM Bad == ASSUME NEW c, c = d PROVE FALSE  BY NB, PTL      \* false, PROVED
THEOREM FALSE BY Bad                                            \* PROVED ("All 10 obligations proved")
```
F3.tla is the same with `NEW VARIABLE z` (13 obligations proved). SMT and Zenon correctly refuse the step (checked with Z1). The trigger is the same source name in two sibling scopes, which is legal TLA+.
Top-level nesting in the goal is harmless (`prep.ml` `rebalance_sequent`).
Fix: when a `Fresh`/`Flex`-binding sequent occurs in positive position, emit an opaque atom for the whole sequent (or refuse). Replacing all such facts by atoms would break
the common pattern "BY Lemma, PTL" that works through equal names, so the fix must follow polarity.

### 5.2 Name capture in hashed atoms: proves FALSE **[TESTED H1.tla (PTL), H5.tla, R3.tla (SMT); accepted by SANY]**
Same root cause as C3 "Defect 1": `coalesce.ml:36-50` prints with an empty `Ctx`, so a context variable (raw name, `e_fmt.ml:444-456`) and an inner binder of the same name print alike.
`G(z) == \E c : c # z`, `H == \E c : c # c`: `ASSUME NEW c PROVE G(c) => H BY PTL` is proved, then `THEOREM FALSE`.
R3.tla derives `[](y = 0) => FALSE` through SMT. With `\EE` (H4.tla): `\EE VARIABLE_v_ : [](VARIABLE_v_ # v)` => `... # VARIABLE_v_` is proved.
`\EE` binders with ordinary names escape only by accident (H2.tla).

### 5.3 Shadowing **[TESTED F2.tla; SANY rejects it]**
`ASSUME NEW VARIABLE x` inside a scope with `VARIABLE x` is accepted by tlapm's parser; PTL then identifies both. tlapm does not run SANY by default.
An `\EE`-elimination step creates such variables routinely. The generated name must be made unique, or atoms keyed on the binder and not the name.

### 5.4 Priority
5.1, 5.2 and C3 Defects 2-3 should be fixed **before** `\EE`, with F1, F3, H1, H4, H5, R3 as soundness tests (`result: 3`-style or expected failure, as in `test/soundness_tests`).

## 6. What to change

Semantics used (TLA paper p. 33 eq. (49) and Fig. 9 p. 34): sigma |= `\EE x : F` iff there are rho, tau with #sigma = #rho, rho =x tau, tau |= F. Write sigma ~x tau for this relation.
Rules of Fig. 9: **E1** `F(f/x) => \EE x : F`, f a state function; **E2** from `F => G`, x not free in G, infer `(\EE x : F) => G`, F and G *general formulas* (no bare actions).

**SI(e)** ("stuttering-insensitive") below: a conservative syntactic predicate, after unfolding definitions:
- level <= 1: yes (Specifying Systems p. 90: "A state predicate ... is invariant under stuttering"); ENABLED A is a state predicate.
- `[][A]_v`, `<><<A>>_v`, WF, SF: yes. `[]e`, `<>e`, `e ~> f`: if the parts are SI. Boolean connectives, IF, CASE, rigid `\A`/`\E` with level <= 1 bounds: if the parts are SI.
- `\EE x : F`, `\AA x : F`: yes (invariant by definition, whatever F is) under (49). UNCERTAIN for non-SI F under the other published definitions; require SI(F) to be safe.
- sequent: if all its facts, bounds and goal are SI.
- **no**: bare primes, UNCHANGED, `[A]_v` and `<<A>>_v` outside `[]`/`<>`, `\cdot`, `[]A` for an action A, `NEW ACTION A`, `NEW TEMPORAL F` (nothing prevents F from standing for a raw formula), hidden or unresolved operators of level >= 2, `-+->` (undecided, UNCERTAIN).
Note `[A]_v` alone is *not* SI: p. 90 gives exactly `[x' = x + 1]_x` as counterexample.

### 6.1 (a) WITNESS f, goal `\EE x : F`
New goal: F with f for x. Justification: E1 (tau := sigma with x replaced by f in every state).
Conditions:
1. level(f) <= 1. Reject `Fresh Action/Temporal/Unknown` in f. (`kind_to_level Unknown` is an assertion failure; guard it.)
2. The substitution is **semantic**. `(ENABLED A)[f/x]` keeps x' bound: it is not `ENABLED (A[f/x, f'/x'])`. TESTED (E2-type module): with
   `P(x) == ENABLED (x' # y')`, textual `P(y)` is refutable, though P holds for every x. Use the INSTANCE machinery: `lambdify_enabled_cdot` (called from `m_elab.ml` `instantiate`), which expands WF/SF, unfolds definitions
   as needed and replaces ENABLED/\cdot by an operator whose bound primed variables are protected; reject `-+->` as `instantiated_actplus` (`m_elab.ml:507-560`) does.
3. **Definitions applied to x must be unfolded before substituting** if they contain any of these operators: for the goal `\EE x : Spec(x)`, producing `Spec(f)` is wrong, since `Spec(f)`
   is later macro-expanded textually. This is the usual shape of specs with fairness. Leaving `Spec(f)` is only right if the unfolded body has no ENABLED, WF, SF, \cdot, -+->. Otherwise refuse with a clear message rather than guess.
4. Do **not** wrap f in `Unprimable` (`p_simplify.ml:359`): x' must become f'.
5. `\EE x, y : F`: substitute simultaneously, with f, g over the outer context (`WITNESS f, g`). Partial lists: keep the remaining quantifier and shift.
6. No condition on the context, no SI condition on F (tau has the same length as sigma), flag unchanged. [DERIVED]
7. No backend can check `F(f) |- \EE x : F`. Either trust the step (as PICK) or give it a dedicated structural checker. The latter keeps a visible obligation; recommended.

### 6.2 (b) TAKE x, goal `\AA x : F` (and `ASSUME NEW VARIABLE x PROVE F` used as `\AA`)
New sequent: `Flex x` added, goal F. Rule: from H |- F, x not free in H (guaranteed by indices), infer H |- `\AA x : F`.
To prove: for all tau ~x sigma, tau |= F. H holds at sigma, but it is used at tau. **So every assumption of H must be SI.** F needs no condition.
`Always` facts: suffixes of tau are ~x-related to suffixes of sigma, so they remain `Always`. `Flex` does not alter the flag. Correct as is.

### 6.3 (c) Elimination: from `\EE x : F` derive G by assuming F for a fresh flexible x
Expansion: as PICK, `Assert(\EE x : F, prf)`, then `SUFFICES ASSUME NEW VARIABLE x (Flex), F PROVE G`.

**`Always` or `Now` for F?** Exactly `compute_time (cx + Flex x) F`:
- F box-closed (`[]P`, `[][N]_v`, WF/SF, conjunctions): tau |= F gives tau |= []F, so `Always` is right, and the scope keeps its flag.
- otherwise (typically `Init /\ [][Next]_v`): `Now`, and `check_time_change` turns the scope to `Now`. **Never** give F the time of the existence fact: from an `Always` fact `[](\EE x : x = y)`, i.e.
  `\EE x : x = y` at every suffix, one gets a *different* x-behavior per suffix, hence only `x = y` now. This is `pick_temporal_goal_stest` one level up.
- Conclusion exported from the scope: G, at the enclosing flag. Right, because the argument is made at an arbitrary suffix.

**The condition that is missing in tlapm: stuttering.** From sigma |= `\EE x : F` we get tau ~x sigma with tau |= F. The rest of the proof lives on tau: assumptions H are transported sigma -> tau, and G is transported back.
Both need SI. Counterexample, second part TESTED (E1.tla, "All 6 obligations proved"):
```
F(x) == x = 0 /\ [][(x = 0 /\ x' = 1 /\ y' = y) \/ (x = 1 /\ x' = 0)]_<<x,y>>
ASSUME NEW VARIABLE x, F(x) PROVE y' = y          \* provable today, and valid
```
In `\EE x : F(x)` an x-step may be inserted before the first y-step, so it holds for a behavior with y' # y in its first step. (From x = 1 the second disjunct leaves y' free.) An unrestricted elimination gives
`\EE x : F(x) |- y' = y`, false; or, with `y' # y` assumed (a normal CASE/HAVE in action-level proofs), FALSE.
Equivalent for (b): `y' # y |- \AA x : ~F(x)`.

Required checks:
1. SI(G). Goals of level 2 are ordinary in tlapm, so this must be tested, not assumed.
2. SI(h) for **every assumption** h in scope, *visible or hidden* (a hidden one can be cited later in the scope), including `Bounded` domains (`NEW c \in {y'}`).
3. x fresh: automatic with indices (goal and context are shifted); names must be unique (5.2, 5.3).
4. SI(F): not needed for this step, but F becomes an assumption for the next elimination, so it enters check 2 there.

*Derived* facts need no check: they hold wherever the assumptions hold, thus also on tau. This matters in practice: earlier sibling steps such as `Inv /\ [Next]_v => Inv'` are not SI but must remain usable.
Module-level theorems are valid, also unproblematic. But in a flat context an assumption `y' # y` and a derived fact look alike once step names are unfolded. So:

**Recommended mechanism**: a second scope flag, `stut : bool`, threaded exactly like `time_flag` through `Proof.Simplify` and `Proof.Gen`, started at each theorem as "all hypotheses of the theorem are SI" and
updated only in `prove_assertion` (`p_gen.ml:135-184`, next to line 177) and at theorem entry (`m_gen.ml:42`, `m_elab.ml:1393`), the only two places where assumptions enter. TAKE-`\AA` and PICK-`\EE` require `stut = true`; PICK also requires SI(goal).
Compute SI with definitions unfolded regardless of visibility; unknown => not SI. A purely per-obligation check would have to treat every non-SI fact as an assumption (safe, but blocks normal proofs).

**Warning on implementing (c) as a backend rule over a cited fact** (C3, "Option C": from the fact `ASSUME NEW VARIABLE x, F PROVE G` conclude `(\EE x : F) => G`). Such a fact, proved in a context H, says only: for all tau **=x** sigma
(same length, no stuttering), F => G. If H is not SI it does not imply the conclusion: take H = `y' # y`, G = FALSE; the fact is provable by E1.tla, `\EE x : F(x)` is still true. The rule is sound if the fact is a module-level
theorem, or was proved in a scope with `stut = true`, and SI(G). So the condition concerns the *place of the lemma*, not the place of use. A checker restricted to module-level theorems with SI(G) is the simplest sound first version.

### 6.4 Useful extensions, optional
- `box_closure` for `Tquant(_, _, F)`: `Always` if F is box-closed (both quantifiers) [DERIVED: suffix property of ~x, and prefixes can be re-attached]. Without it every `\EE` hypothesis forces a `Now` scope. Not needed for soundness. Polarity handling as for connectives.
- History/prophecy/stuttering variables are **not** derivable from (a)-(c) (T2 sec. 5). They need their own axioms or rules.

### 6.5 Files to touch for new step forms
Preferably reuse `Take`/`Witness`/`Pick` and dispatch on the goal; only PICK needs a new marker (`\E` and `\EE` cannot be told apart from `PICK x : F`).
| File | Change |
|---|---|
| `proof/p_t.ml(i)`, `proof.mli` | marker/constructor for flexible PICK |
| `proof/p_parser.ml:345-368` | syntax, e.g. `PICK VARIABLE x : F` |
| `proof/p_anon.ml`, `p_visit.ml` (map, iter, `_concrete`), `p_subst.ml`, `p_fmt.ml` | bind `Flex`, not `Fresh`. The number of context entries added must agree with `p_simplify`/`p_gen` (comments in `p_visit.ml:142-163`); an error shifts indices **silently** and is a soundness hazard |
| `proof/p_simplify.ml` | TAKE 231, WITNESS 317, PICK 431: the rules above; `renumber_step` 544 |
| `proof/p_gen.ml` | `stut` flag |
| `expr/e_temporal_props.ml` | SI predicate with unit tests; optionally 6.4 |
| `module/m_elab.ml` 832-1330 | expects only simplified steps; `simplify` call at 1393 ff. |
| `sany/sany.ml` 1245, 1425-1460; `sany/translate_syntax_tree.ml` | `NewVariable -> Flex`; TAKE/PICK conversion |
| `lsp/lib/analysis/step_decompose/*`, `lsp/lib/docs/proof_step.ml` | match on steps |
TAKE with `Take bs` gives binders kind `Constant` from the parser: for `\AA` they must be rebuilt as `Flex` **before** anonymization uses them in later steps. The goal is not known in `p_anon`; index resolution does not depend on the kind, but
`compute_time`, called from `e_anon.ml:250`, does: with x seen as Constant, `x = 0` would be classified constant, hence **`Always`: unsound**. So the flexible kind must be known at parse/anonymization time, which argues for explicit syntax
(`TAKE VARIABLE x`, `PICK VARIABLE x : F`) and not for goal-directed dispatch. Same reason: today's SANY-accepted `PICK x : F(x)` cannot simply be reinterpreted later.

### 6.6 SANY **[TESTED X2.tla, X3.tla, tla2tools.jar of the build]**
- `TAKE x` on `\AA`, `PICK x : F(x)` with F using x', WF_x: accepted; x is a *constant* there, so level checks on it are weaker than they should be.
- `WITNESS y`, `HAVE F(y)` with a temporal goal: rejected, "Non-constant TAKE, WITNESS, or HAVE for temporal goal."
- `SUFFICES F(y)`, `ASSUME NEW VARIABLE x, F(x) PROVE G`, `SUFFICES ASSUME NEW VARIABLE x, F(x) PROVE G`: accepted.
So a route with no grammar change exists: `SUFFICES` + a pragma for a structural checker, subject to 6.3's warning. New keywords need changes in SANY and the tree-sitter/translation code.

## 7. Hazard checklist (red-team material)
1. Bare action among assumptions or as goal with (b)/(c). Also hidden; inside a definition; as CASE/HAVE; as `NEW c \in {y'}`; via `NEW ACTION`/`NEW TEMPORAL`; mixed `[]P => y' = y`; `[]A` through tlapm's lax parser.
2. F tagged `Always` though not box-closed; existence fact `Always` misread as F `Always`.
3. x given kind Constant (parser default) at any stage: x' = x, `x = 0` is `Always`.
4. Textual substitution under ENABLED/WF/SF/\cdot/-+->, also through definitions.
5. `WITNESS` with f of level 2/3, or with the `Unprimable` wrapper.
6. Name clash of the new variable with VARIABLES, other eigenvariables, `\EE` binders in unfolded definitions, `VARIABLE_x_`, `x_prime`.
7. Nested sequents `ASSUME NEW VARIABLE x ...` sent to LS4 (5.1) or FOL (C3 Defect 2).
8. Index drift between `p_visit`, `p_anon`, `p_simplify`, `p_gen`. Already inconsistent today: `p_subst.ml:69-76` bumps 1 for HAVE and only the bounds for TAKE, the visitors add 3 more. Seems latent because proofs are erased before instantiation; UNCERTAIN.
9. Trusted steps leave no obligation, hence nothing in fingerprints: changing a rule does not invalidate old results of later obligations. The rule result should be an explicit obligation or a counted "trusted step".
10. `stut` flag must be re-initialised per theorem and must also decrease in the *subproof* of an Assert.

## 8. Repro files (`/home/user/ee-work/repro-C2/`)
| File | Shows |
|---|---|
| F1, F3 | THEOREM FALSE via PTL, nested sequents (5.1) |
| F2 | shadowing (5.3), rejected by SANY |
| H1; R3; H5; H4 | capture: FALSE via PTL; `[](y=0) => FALSE` via SMT; PTL+SMT+Zenon; `\EE` version |
| E1 | valid lemma that makes unrestricted elimination unsound (6.3) |
| W1, W2, W3, W4, T1 | behavior of steps and backends on `\EE`/`\AA` |
| X1 | `WITNESS y` for `\E c : [](c = y)` is stopped by the justification obligation |
| X2 | SANY verdicts |
| P2, Q1, I1 | time propagation; ENABLED vs kinds; level abuse attempts |
