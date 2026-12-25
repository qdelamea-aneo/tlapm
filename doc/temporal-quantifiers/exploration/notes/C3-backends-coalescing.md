# C3 - Temporal quantifiers in the tlapm back-end pipeline

Repo `/home/user/tlapm`, HEAD 3d9a552. "TESTED" = run with a tlapm built from an unmodified copy of HEAD
(`/tmp/claude-0/s/196480233481/scratchpad/c3/head/bin/tlapm`; back-ends and library taken from the 1.6.0-pre release).
Everything else is from code reading. Test files: `/home/user/ee-work/notes/C3-tests/`.

## 0. Executive answer

* No back-end prints `\EE` as `\E`. Zenon, Isabelle, SMT and THF all refuse. No soundness bug of that kind.
* PTL (LS4) already treats `\EE x : F` as an opaque atom (not an error): `P => P` with P an `\EE` is provable today.
* But the atom's identity is a hash of the *pretty-printed text*, and the printer does not separate names bound
  inside the atom from names of context hypotheses. Result: **upstream tlapm proves FALSE today, without `\EE`** (sec. 3).
* Two more existing defects sit exactly on the path `\EE` rules would use: ENABLED expansion keyed by variable *name*
  (sec. 4.2), and the first-order reading of nested `ASSUME NEW VARIABLE x, []P(x) PROVE Q` (sec. 3.4).
* These must be fixed before any `\EE` rule is added; an `\EE` rule on top of them is not trustworthy.

## 1. Pipeline (src/backend/prep.ml)

`ship` (1865) for each obligation:
1. `find_meth` (1625): reads pragmas from visible facts whose head is a `Bpragma` definition; methods list.
2. `prepare_obligation_with_effects` (1770): splits pseudo-methods (ExpandENABLED, ExpandCdot, AutoUSE, Lambdify,
   ENABLEDaxioms, ENABLEDrewrites, ENABLEDrules, LevelComparison) from real provers; the pseudo-methods are booleans.
   Fingerprint: `write_fingerprint (add_expr_level ob)` BEFORE expansion (1835), or after it when AutoUSE is used (1818-1833).
3. `normalize_expand` (1292) = `normalize_expr` (1194: `expand_defs`, `Expr.Elab.normalize`, `rm_expr_level`)
   then `expand_enabled_cdot` (1221), an if/else chain: only ONE pseudo-method acts, priority
   expand ENABLED/cdot > lambdify > levelcomparison > enabledaxioms > enabledrewrites > enabledrules.
   A `Failure` gives a NotTried result and the goal is replaced by FALSE (1384), with `expand_success=false` so no prover runs.
4. `trivial` (847), only for `Ob_support`: goal TRUE, or a context fact equal by `Expr.Eq.expr`.
5. Front-end by method (1949-1957): `Method.LS4 _ -> Pltl.process_obligation`, everything else -> `Action.process_obligation`.
6. `really_ship`/`prove_with` -> back-end printer.

Exceptions: `zenon_prove`, `ls4_prove`, `isabelle_prove`, `zipper_prove` catch only `Failure` (494, 532, 579, 631);
`gen_smt_solve` catches everything (757). An `Assert_failure` in a front-end is not a `Failure`.

## 2. What each pass does with Tquant

| Pass | file:line | Behaviour | Verdict |
|---|---|---|---|
| Visitors `map`/`iter`/... | expr/e_visit.ml:313 | binds names as `Flex v` and recurses | correct |
| Levels | expr/e_levels.ml:665 | `make_level_info_arity 3 0`: always level 3, even `\EE x : x = y` | sound |
| `(\EE x:F)'`, `ENABLED (\EE x:F)` | e_levels.ml:502, 529 | `assert (arg_level <= 1)` / `<= 2` | aborts the WHOLE tlapm run (TESTED). Illegal TLA+, SANY normally rejects |
| Constness | expr/e_constness.ml:85 | `false` | correct |
| Time Now/Always | expr/e_temporal_props.ml, `box_closure` fallthrough | not box-closed -> `Now` | sound, incomplete (sec. 6.4) |
| Substitutivity | expr/e_substitutive.ml:90 | keeps `scope`, bumps index | OK, reasoning below |
| `Expr.Eq` | expr/e_eq.ml:45 | `q = r && us = vs && expr e f` | incomplete: compares binder hints structurally, incl. attached properties, so not alpha-equivalence. Compare lengths instead |
| `LevelComparison` | expr/e_level_comparison.ml:287 | same `rs = vs` | incomplete |
| Fingerprints | backend/fingerprints.ml:302 | `$Tquant(<0|1><ids>.<body>)` | OK, sec. 5 |
| symbol_commute, prime | frontend/action.ml:169 | `assert false` | crash, unreachable for legal TLA+ |
| symbol_commute, `[]` | action.ml:188 | `[] \AA x:F` -> `\AA x:[]F` | valid equivalence |
| symbol_commute, `<>` | action.ml:213 | `<> \EE x:F` -> `\EE x:<>F` | valid equivalence |
| `coalesce_modal` (FOL) | frontend/coalesce.ml:317-391 | no Tquant case: recurses into body; the Tquant node SURVIVES | then rejected by every FOL back-end |
| `vars_visitor` | coalesce.ml:255 | bumps `max_bound_idx`, recurses | correct |
| `coalesce_fol` (PTL) | frontend/pltl.ml, last case of `coalesce_fol` | whole node -> `Opaque hash` | sound only if hash is injective: it is not (sec. 3) |
| ls4.ml:285 | inside the commented-out block (lines 35-469) | dead code; "does not handle yet temporal quantifiers" is never raised | |
| ls4.ml live visitor | 471-580 | never sees Tquant after Pltl; fallthrough 570 would print "failure: fol" and recurse | unreachable |
| Zenon | backend/zenon.ml:299 | `unsupp "\\AA or \\EE"` | in a fact: fact omitted (485-491, sound); in goal: `Failure` (504) |
| Isabelle | backend/isabelle.ml:300-305 | `raise (Unsupported rep)` | outer fact omitted (523-530); goal: `Failure` (680) |
| SMT, cvc5, Z3, yices, veriT, Spass, TPTP | backend/smtlib.ml:411 | `error "Unsupported expression"` | the ENTIRE obligation fails, even if the `\EE` is an irrelevant fact |
| THF (Zipperposition) | backend/thf.ml:392 | `error "Unsupported expression"` | idem |
| Encode.* | src/encode | no Tquant case, generic visitors | rejected later by the printer |
| `Encode.Rewrite.elim_flex` | encode/n_rewrite.ml:180-218 | eliminates only `Flex` hyps of sequents; an `x'` of a Tquant variable makes `Option.get` fail at 187 | reported "Unexpected error in SMT back-end" (TESTED, `\EE k : (k = 1)'`) |
| Type.Synthesize | type/t_synth.ml:1220 | binder typed `TAIdv`, kept | harmless, later rejected |
| Type visit/collect | type/t_visit.ml:212, t_collect.ml:52 | Flex binder / collects | harmless |
| `src/abstractor.ml` | excluded by src/dune:17 | dead code. If revived, line 169 is wrong: `equal d1 d2 (List.length h1)` drops `env +` | not compiled |

Would `\EE -> \E` have been unsound? Yes, in the direction `\EE x : F  =>  \E c : F(c)`: `\EE x : <>(x=0) /\ <>(x=1)`
is true and `\E c : <>(c=0) /\ <>(c=1)` is false. Nobody does this. The printers must keep refusing, or receive an opaque atom.

Substitutivity (e_substitutive.ml:90): for `Op(a) == \EE x : G(x,a)`, `a` is declared Leibniz iff no modal operator
(`'`, `[]`, `<>`, ENABLED, UNCHANGED, Sub, Tsub, Fair, ~>, \cdot, -+->: these set `scope=false`) encloses it.
Then the formula depends on `a` only through its value in the first state, also under the stuttering-closed semantics. Sound.

Observed behaviour (T2.tla, TESTED):
`(\EE h:[](h=y)) => (\EE h:[](h=y))` BY PTL: proved. Same goal with SMT, Zenon, Isa: failed (unsupported).
`(\EE h:..) => (\EE k:..)` (alpha-variant) BY PTL: failed. `(\EE..) => (\AA..)`: failed, as it should.
`ASSUME \EE h:[](h=y) PROVE 1+1=2` BY SMT: failed (irrelevant fact kills SMT).
`ASSUME \EE h:[](h=1) PROVE \EE h:[](h=1)` OBVIOUS: failed (default provers are FOL; S1.tla).

## 3. Coalescing: mechanism and defects

### 3.1 PTL (frontend/pltl.ml)
`process_eob`: `rename_with_loc`, expand fairness, leadsto, `[A]_v`; `expand_domains` (`NEW c \in S` -> NEW c + fact);
`box_assumptions` (facts of time Always get `[]`); compute levels; `coalesce_fol`.
Kept: /\ \/ => <=> ~ TRUE FALSE [] <> ' , bullet lists, sequents. Everything else, including any `Quant`, `Tquant`, `Ix`:
`Coalesce.coalesce cx (canonicalize_lambda_names cx e)` = `Opaque ("h" ^ base32 (md5 (printed text)))`.
No parameters. Rigid variables of the context simply occur by name inside the text.

Semantics that justify it: interpret atom p at position i as `sigma^i |= e`. This is legitimate for ANY formula e, so it is
legitimate for `\EE x:F`. The only requirement: same atom => semantically equal formulas.

### 3.2 FOL (frontend/action.ml + coalesce.ml)
Expand `[A]_v`, UNCHANGED; commute prime/[]/<>; then `coalesce_modal`:
* `v'` -> `Opaque "v#prime"` (coalesce_primed_var, 191), by NAME;
* `[]F, <>F, ~>, ENABLED, \cdot, UNCHANGED, e'` (331-343) -> `Apply (Opaque hash, vars)`, `vars` = all free Fresh and Flex
  indices, sorted (`compute_vars`);
* application of an operator with a non-Leibniz argument of level > 0 -> `coalesce_operator` (71): name = hash of the application, with
  constant-level or Leibniz arguments replaced by `*`.

Why `vars` contains flexible variables without being unsound: the hash text contains the variable names, so `[](x=1)` and
`[](y=1)` are different symbols and `x = y` does not relate them. Interpretation: `h(d,c) := sigma |= F[c:=value]`, ignoring `d`.
If someone made the name independent of the flexible variable (e.g. canonical `#1`) while keeping it as a parameter,
`x = y |- [](x=1) <=> [](y=1)` would become provable: UNSOUND. Flexible variables must be part of the atom's identity.

### 3.3 DEFECT 1: name capture in `crypthash` (existing bug, no \EE needed)
`crypthash` (coalesce.ml:36) prints with `(scx, Ctx.dot)`. Context hypotheses are printed from the Deque with their raw name
(e_fmt.ml:450), binders inside the expression through `Ctx`, whose freshness check knows only other `Ctx` names (ctx.ml `maybe_adj`).
`rename_with_loc` prefixes both the hypothesis `NEW x` and an inner bound constant `x` with the same `CONSTANT_x_`
(`with_unique_identifiers = false`, coalesce.ml:138). After definition expansion both may occur in one atom. The code has the comment
"to fix it to use Ix instead of variable names" (line 35).

B1.tla, TESTED on HEAD: "All 9 obligations proved"; accepted by SANY:
```
F(a) == \E x : x # a
G == \E x : x # x
THEOREM Bad == FALSE
<1>1. ASSUME NEW x PROVE G
  <2>1. F(x)
    <3>1. 0 # x \/ 1 # x BY SMT
    <3>2. QED BY <3>1 DEF F
  <2>2. QED BY <2>1, PTL DEF F, G      \* both print "\E CONSTANT_x_ : CONSTANT_x_ # CONSTANT_x_"
<1>2. QED BY <1>1 DEF G
```
Same in the FOL path (B6.tla, TESTED, proved by both SMT and Zenon, accepted by SANY):
`F(a) == \A x : [](v=v => x \notin a)`, `G(a) == \A x : [](v=v => a \notin x)`, `ASSUME NEW x PROVE F(x) => G(x)`.
False for `x = {}`. The atoms have equal text and the same sorted parameter list.

Temporal version (B2.tla, TESTED): `map_rename` does not rename a Tquant binder in the node (coalesce.ml `rename`, Flex case returns the
old `name`; e_visit.ml:1599), so ordinary names do not collide (`x` vs `VARIABLE_x_`): B3.tla behaves correctly (TESTED).
This is luck: with a binder called `VARIABLE_x_`, `F(a) == \EE VARIABLE_x_ : [](VARIABLE_x_ # a)`, tlapm proves
`F(x) => \EE VARIABLE_x_ : [](VARIABLE_x_ # VARIABLE_x_)`, i.e. TRUE => FALSE. Accepted by SANY.

Shadowing in the source (`ASSUME NEW x, x = 1 ... ASSUME NEW x PROVE x = 1` BY PTL) is also proved (S1.tla), but SANY rejects it
("Multiple declarations"), so only tlapm run without SANY is exposed.

### 3.4 DEFECT 2: nested `NEW VARIABLE` sequents in FOL (existing bug)
A usable fact `ASSUME NEW VARIABLE x, []P(x) PROVE Q(x,x')` is sent to SMT after `elim_flex` (n_rewrite.ml:197) turned
the nested `Flex x` into two rigid constants: `\A x, x_prime : h(x) => Q(x,x_prime)`. The modal atom `h(x)` becomes a function of the
CURRENT VALUE of x, and `x'` becomes independent of it. That is stronger than the fact.
N2.tla, TESTED on HEAD: "All 8 obligations proved", accepted by SANY:
```
THEOREM Lem == ASSUME NEW VARIABLE x, [](x = 1) PROVE x' = 1     \* valid
THEOREM Bad == ASSUME NEW VARIABLE x PROVE ~[](x = 1)            \* false: x constantly 1
BY ONLY Lem, SMT
```
Derivation: `\A d,d' : h(d) => d' = 1` entails `\A d : ~h(d)`. It needs the same variable name in both places (the hash contains it);
sibling scopes with the same name are legal. In N1.tla (same idea, variant steps) SMT succeeds, Zenon and Isabelle failed on that instance;
that does not show they are safe (Zenon also has a printing rule for nested Flex, zenon.ml:214).

RELEVANCE: this is precisely the shape an `\EE`-elimination step produces (`ASSUME NEW VARIABLE x, F(x) PROVE G`).
Sound treatment: a nested sequent binding a Flex may be read first-order only if no modal/temporal atom in it depends on that variable
(then every pair (value, next value) is realised by some behaviour). Otherwise omit the fact or make the whole sequent one opaque atom.

## 4. ENABLED / \cdot machinery (expr/e_action.ml)

### 4.1 How it works
`expand_action_operators` (2347): compute levels; `auto_expansion_of_defs` (146) expands definitions whose level could hide primes
(fails without AutoUSE; declared operators of too high level fail); `lambdify_action_operators` (846); `replace_action_operators_with_quantifiers` (1071).
In the scope of a prime inside ENABLED, `Ix n` goes to `flex_to_fresh_opaque` (489): looks up the hypothesis and, if `Flex name`,
produces `Opaque (name ^ "#" ^ nesting)`; the set `h` of these strings becomes the LAMBDA parameters / `\E` bounds.
Variables are therefore discovered syntactically from occurrences, not from a list of all VARIABLES.

Flex hypotheses of the proof context (NEW VARIABLE, VARIABLES): handled, same constructor.
Tquant-bound variables: handled, because `map_visible_hyp` inherits `map` which pushes `Flex`. `\EE k : ENABLED (k'=1)` expands correctly
(TESTED, T3.tla; then SMT refuses the `\EE`). ENABLED rewrites `ENABLED (x' = t) -> TRUE` (1967) also apply to them, correctly.
Tquant INSIDE ENABLED: rejected by the level assertion (e_levels.ml:529), whole run aborted.

### 4.2 DEFECT 3: variables identified by name (needs \EE)
Two different `Flex` with the same name in scope are merged. Without `\EE` that needs source shadowing; with `\EE` it only needs definition
expansion. B9.tla, TESTED on HEAD, accepted by SANY:
```
F(a) == \EE x : [](ENABLED (x' # a'))        F0 == \EE x : [](ENABLED (x' # x'))
VARIABLE x
THEOREM NoExp == F(x) => F0  BY PTL DEF F, F0                  \* fails, correct
THEOREM Bad   == F(x) => F0  BY ExpandENABLED, PTL DEF F, F0   \* PROVED, false
```
Dump after expansion: `\EE x_1 : [](\E x_1_1 : x_1_1 # x_1_1)` for both sides.
Fix: key on the binder (absolute position in the context), not on the name. `coalesce_primed_var` and `n_rewrite.ml:187` have the same flaw.
`collect_vars` (1421) and `E_visit.collect_primed_vars` are also name-keyed; there a clash only enlarges the intersection, so the
"disjoint primed variables" test of ENABLEDaxioms stays conservative.

### 4.3 Substitution into ENABLED: decisive for the \EE-introduction rule
`F(t) => \EE x : F(x)` must use SEMANTIC substitution of the state function t for x. Textual substitution does not commute with ENABLED,
\cdot, and therefore WF/SF. Example: `F(x) == ENABLED (x'=1 /\ y'=2)`, t = y: textual instance `ENABLED (y'=1 /\ y'=2)` = FALSE,
semantic instance = TRUE. So the textual instance is generally the wrong formula. The converse error (textual instance true, semantic false) is
what breaks soundness: `F(x) == ~ENABLED (x'=1 /\ y'=2)`, t = y: textual instance TRUE, but `\EE x : F(x)` is FALSE.
tlapm has the right tool: `Expr.Action.lambdify` (2302; comment 2307 cites Specifying Systems 17.8, expands WF/SF first), applied to
every instantiated module by `lambdify_enabled_cdot` (module/m_elab.ml:269, called at 601).
Consequence: any witness rule must lambdify F before `app_expr`, or refuse F where x occurs under ENABLED/\cdot/WF/SF.
The side effect: the user faces the `EnabledWrapper`/LAMBDA form, not `WF_vars(Next(t))`. Usability to be tested in the experiment phase.

## 5. Fingerprints
Distinct: `$Quant(` vs `$Tquant(`; quantifier digit 0/1 distinguishes `\AA` / `\EE`; bound names are not included (only numbering by first
occurrence, 0 if unused), so `\EE x:F(x)` and `\EE y:F(y)` share a fingerprint, correctly. Bound variables print as `$PRM(n)`, context ones as `$VAR(n)`.
`$Tquant(%d` has no separator before the ids, but the first digit is always one character, so no ambiguity.
Pragmas print as `$BPragma(name)`: a new rule under a new pragma name gets its own fingerprint.
CAUTION: a result is cached under the fingerprint; when a soundness bug is fixed in a front-end, old fingerprints keep the bogus "proved".
Any fix for sec. 3-4, or a change in an `\EE` rule, needs a fingerprint invalidation (e.g. a salt or a new magic number in fpfile.ml).
Also, a side condition decided outside the obligation must be put in the fingerprint, as done for ENABLEDrules (584-593: `;Level<=1` / `;Level>1`).

## 6. Sound abstraction of `\EE x : F`

### 6.1 Atom identity (both translations)
Replace the printed-text key by a serialisation of the de Bruijn term (fingerprints.ml is a starting point, but it ignores differences
between free variables: it numbers them by first occurrence, so it must not be reused unchanged):
* bound variables (rigid or flexible, any binder): de Bruijn index -> alpha-equivalent formulas get the same atom;
* free FLEXIBLE variables, declared STATE/ACTION/TEMPORAL operators, `Unknown`-kind declarations, operator-shaped constants, hidden definitions:
  absolute position in the context (`Deque.size cx - n`), stable for facts at different depths and the goal;
* quantifier kind and `Quant`/`Tquant` tag included; strings and names length-prefixed or escaped.
### 6.2 PTL
Closed atom: free rigid constants also by absolute position. `\EE x : F` -> `Opaque key`, no parameters. Already the architecture; only the key changes.
### 6.3 FOL
Add a Tquant case in `coalesce_modal_visitor` BEFORE recursion, next to `[]` etc. (coalesce.ml:331): `Apply (Opaque key, params)`, where
`params` = free order-0 `Fresh Constant` variables only, replaced in the key by placeholders numbered by first occurrence, passed in the same order.
Justification: `h(d1..dn) := sigma |= (\EE x:F)[c_i := d_i]` is a well-defined rigid-value interpretation; equal keys mean the same F up to renaming c_i,
so `c = d |- atom(c) <=> atom(d)` is valid. Flexible variables are never parameters.
Abstraction happens at the outermost Tquant, so a Tquant-bound variable is never free in an emitted atom.
The existing modal atoms should use the same key (fixes DEFECT 1; passing flexible variables remains harmless but useless).
Benefit: SMT/THF stop failing because of an irrelevant `\EE` fact.
Do the `[]\AA`/`<>\EE` commutations hurt? No for soundness; they can prevent atom matching if only one side is commuted. Easier: drop these two cases.
### 6.4 Time
`\EE x : F` with F box-closed is itself box-closed (the suffix of a witness is a witness), likewise `\AA` (prepend the original prefix).
Optional improvement for `box_closure`; today such facts are `Now`, so `[](\EE x:[]P)` does not follow from the fact by PTL.

## 7. Wiring of an existing pragma rule: ENABLEDrules as template

1. library/TLAPS.tla:372 `ENABLEDrules == TRUE  (*{ by (prover:"enabledrules") }*)` -> `Bpragma (name, TRUE, args)`. As a fact it is just TRUE.
2. prep.ml `find_meth` -> `compute_meth` (1402): string match `Some "enabledrules" -> Method.ENABLEDrules` (1597).
3. method.ml: constructor (57), `timeout`, `scale_time`, `pp_print_tactic`, `prover_meth_of_tac`; method_prs.ml:52,132 (old syntax);
   prep.ml: `get_prover_name` (879), `prove_with` (assert false case), filters (1691-1701, 1796-1807), `ship` asserts (1932-1939).
4. backend/fpfile.ml: constructor in the on-disk format V13 (63), record field (121), conversions (255, 298, 331, 462, 492, 781, 855, 976).
   The header says never to change existing format modules: a new persistent method should mean a V14. UNCERTAIN: whether a pseudo-method that is
   never recorded as a result could stay out of this file; ENABLEDrules does get recorded as NotTried on failure (prep.ml:1357, 1364-1379).
5. Rule itself: e_action.ml:2030 `enabled_rules`: if the goal is `ENABLED A => ENABLED B` it is replaced by `A => B` (same for <=>); the
   remaining obligation goes to the other prover given in the BY (`BY <1>1, ENABLEDrules`), or the defaults.
6. Side condition (A=>B must hold for ALL steps, so context facts must have level <= 1): computed on the PROOF TREE in module/m_elab.ml:1112-1211
   (max level of visible facts, propagated through steps; `find_proof_directive` recognises the pragma by its name string "ENABLEDrules", 1186),
   stored in the property `enabledaxioms` (e_t.ml:1942), checked at prep.ml:1274, included in the fingerprint.

PTL is simpler: TLAPS.tla:130 `PTL == TRUE (*{ by (prover: "ls4") }*)` -> `Method.LS4` -> `Pltl.process_obligation` -> `Ls4.pp_print_obligation`
-> `ptl_to_trp -i $file | ls4`; success = output contains "UNSAT" (prep.ml:518).

## 8. Where to host the \EE rules

Option A, pseudo-method à la ENABLEDrules (goal rewriting in `expand_enabled_cdot`). Cheapest. Fits:
* introduction with witness: goal `\EE x:F` rewritten to semantic `F(t)`. Needs t from the user: pragma with argument, `EEWitness(t)`;
  `Bdef`/`@` arguments today only accept string/number (compute_meth 1451-1510), so the argument mechanism must be extended.
  Conditions: t of level <= 1, no capture, substitution under ENABLED via lambdify (4.3).
* monotonicity `F => G |- (\EE x:F) => (\EE x:G)`: goal rewritten to the open premise under `NEW VARIABLE x`.
Drawback: works on one flat obligation after definition expansion; pattern matching on expanded goals is fragile; one pseudo-method per obligation.

Option B, proof-step level: elimination as `PICK`/`SUFFICES ASSUME NEW VARIABLE x, F PROVE G`, introduction as a temporal WITNESS.
Best for usability and matches Lamport's natural style, `ASSUME NEW VARIABLE x, F(x)` is already parsed and gets into the context as `Flex`.
Requires parser + p_simplify/p_gen + SANY changes. Most invasive, SANY is a different project.

Option C, small checker back-end, `Method.TemporalExists`, run instead of a prover: goal and named facts are compared to rule schemas syntactically,
modulo alpha, like `trivial`/ENABLEDaxioms (which rewrites a matching goal to TRUE). E.g. from the fact
`ASSUME NEW VARIABLE x, F(x) PROVE G` conclude `(\EE x:F(x)) => G`.

RECOMMENDATION: C for elimination, A or C for witness introduction, then the opaque atoms (6) let PTL combine the resulting facts.
No SANY change is needed: users write ordinary `ASSUME NEW VARIABLE` lemmas and cite a pragma.
The rules should be applied on an un-coalesced obligation, so in `expand_enabled_cdot` (or before `expand_defs` for matching by definition name).

Side conditions the host must be able to check:
* elimination, context: Gamma, F |- G / Gamma, \EE x:F |- G. x not free in Gamma, G (automatic by scoping when the premise is a closed
  fact with its own `NEW VARIABLE`), AND Gamma, G invariant under stuttering, because the witness lives on a behaviour that is only
  stuttering-equivalent to the current one. An action-level fact such as `y' = y+1` or raw TLA in Gamma or G breaks this. `SUFFICES`-style use inside a context with
  `Now` action facts must be refused. tlapm has no stuttering-invariance check at all; level alone is insufficient (`[]`(y'=y+1) has level 3).
* premise as a fact: if it was proved under local assumptions, these are assumptions on the original behaviour, not on the witness. Same mechanism
  as the `enabledaxioms` proof-tree analysis, with a different predicate.
The exact rules and their proofs belong to the theory notes; here only the feasibility of checking them is assessed.

## 9. Work list for the designer (ordered)
1. Replace `crypthash` text key by a de Bruijn key; same for primed variables (fixes DEFECT 1). Upstreamable on its own.
2. Key ENABLED/\cdot expansion on binders, not names (DEFECT 3).
3. Restrict FOL reading of nested `NEW VARIABLE` sequents (DEFECT 2).
4. Fingerprint invalidation for 1-3.
5. Opaque Tquant atoms in the FOL front-end; `Expr.Eq` modulo names; turn assertion aborts into errors.
6. Stuttering-invariance checker, witness and elimination rules.
Regression tests: B1, B2, B6, B9, N2 must FAIL afterwards; T2 `A1` must still pass; T2 `A2` should start to pass.

## 10. Not verified
* Whether DEFECT 1 can appear in realistic specs: needs a bound name equal to a context name after expansion. Plausible for `\EE h : Inner(h)`
  style specs with common names, but only seen in crafted files.
* Zenon/Isabelle on nested Flex sequents: one failed attempt each, no analysis.
* `Expr.Eq` on Tquant hints: whether polymorphic `=` over properties could raise.
* Whether the lambdified form is workable for users in WF/SF proofs.
* `vars_visitor` Defn case (coalesce.ml:236-250) changes `cx` without adjusting `max_bound_idx`; believed unreachable since visible definitions are expanded.
