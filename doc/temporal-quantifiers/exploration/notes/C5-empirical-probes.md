# C5 — Empirical probes: what tlapm does today with \EE and \AA

Tested code: `/home/user/tlapm` at `3d9a552e` (11 Dec 2026), OCaml 5.5.2, sources untouched. Date of runs: 2026-12-23.
All file:line references are relative to `/home/user/tlapm`.

## 1. Answer in brief

1. `\EE` / `\AA` parse and survive elaboration, but **no backend and no proof step knows anything about them**. The only `\EE` facts provable today are those where the whole `\EE` formula is an opaque atom (propositional reasoning or `[]F => F`, through PTL or through a folded definition).
2. **No probe obtained a false theorem by treating `\EE` as `\E`, by commuting it with other operators, or by a Leibniz step under it.** FOL backends refuse the formula; Leibniz, necessitation and rigid-instantiation attacks all failed.
3. **Four soundness holes in existing machinery did prove false theorems.** Each also works with no `\EE` at all. Three give `THEOREM FALSE` with "All n obligations proved", exit 0, under both parsers; the fourth (fingerprints) does so with `--threads 1` or on a second run.

| hole | needs \EE? | yields FALSE | repro (module dir under `/home/user/ee-work/probes/`) |
|---|---|---|---|
| H1 name capture in coalesced atoms | no, but `\EE` binders are affected too | yes | `d_follow/d01b_capture_false`; with `\EE`: `d_follow/d02b_capture_ee_rigid` |
| H2 PTL drops binders of a nested ASSUME/PROVE | no; it hits exactly the natural `\EE`-elimination lemma shape | yes | `g_false/g01_nested_false`; with `\EE`: `d_follow/d08b_nested_ap_ee` |
| H3 fingerprint collision for unbounded `\A`/`\E` | no | yes | `e_isolate/e02_fp_false` |
| H4 `Expr.Eq` ignores all CASE arms after the first | no | yes | `e_isolate/e06_case_false` |

H1 is a variant of a hole upstream already tracks: `test/soundness_tests/issue310_*` (8 tests are marked `known: https://github.com/tlaplus/tlapm/issues/310`). I found no test in the repo for H2, H3 or H4. UNCERTAIN: whether they are already reported upstream; the issue tracker could not be queried from this session.

## 2. Setup and how to reproduce

- The first `make` had failed (`make 2`); the coordinator rebuilt the opam switch and the second build ended with `make 0`. I did not build anything.
- `_build/install/default/bin/tlapm` run directly does not work: it is a symlink into `_build/default/src`, so `src/paths.ml` looks for backends in the wrong place ("Executable zenon not found"). I made a dereferenced copy, which is relocatable and is a frozen baseline for later comparison:
  `cp -rL /home/user/tlapm/_build/install/default/. /home/user/ee-work/tlapm-baseline/` (160 MB).
- Command used for each probe (also on the first line of each `out.<parser>.txt`):
  `cd <probe dir>; env -u JAVA_TOOL_OPTIONS -u _JAVA_OPTIONS /home/user/ee-work/tlapm-baseline/bin/tlapm --cleanfp --toolbox 0 0 --threads 1 --parser {tlapm|sany} <module>.tla`
- Runner: `python3 /home/user/ee-work/probes/tools/run.py /home/user/ee-work/probes/tools/<group>.py [regex]`. Results in `<group>.results.json`; table by `tools/table.py`.
- **`--parser sany` is broken in this container unless both `JAVA_TOOL_OPTIONS` and `_JAVA_OPTIONS` are unset.** The JVM prints "Picked up ..." and tlapm merges it into the XML ("XML parsing failed: expected root element").
- Backends checked on `probes/smoke/smoke.tla` and control probe `b00`: SMT (Z3), Zenon, Isabelle and LS4 all prove trivial goals; an invalid control (`c00`) is not proved by any.
- Inspecting obligations: `--debug tempfiles` keeps the backend inputs in `.tlacache/<module>.tlaps/tlapm_*.{ls4,smt,znn,thy}`; `-v` prints the obligations; `--printallobs` adds them to toolbox messages. `--noproving` only reports stored fingerprints. Samples in `probes/dbg/`.

## 3. Soundness holes, in detail

### H1. Name capture in coalesced atoms (`src/frontend/coalesce.ml`)

`crypthash` names an atom by hashing the *printed* expression. After operator expansion a free identifier can print exactly like a bound one, so two different formulas become the same atom.

```tla
D(a) == \A d : d = a
R    == \A d : d = d
THEOREM ASSUME NEW d PROVE R => D(d)   BY PTL DEF D, R     \* PROVED, false
```
LS4 input is `h -> h` with the same hash on both sides. Renaming the binder in `D` makes it fail (`e07`, `e08`), which isolates the cause. `d01b` extends this to `FALSE`.

With `\EE` (all PROVED, all false):
- `d02b`, natural names, PTL: `D(a) == \EE x : \A d : [](x = x /\ d = a)`, `R == \EE x : \A d : [](x = x /\ d = d)`, prove `ASSUME NEW d PROVE R => D(d)`.
- `d02`, PTL, the `\EE`-bound variable itself captures: free flexible `x` is printed `VARIABLE_x_`, whereas a `\EE`-bound variable keeps its source name. So a clash needs a binder literally called `VARIABLE_x_`. This is an accident of `rename_with_loc`: its `Flex` case (coalesce.ml:155-158) returns the *old* name to `map_rename`, so the binder is not prefixed. "Fixing" that line would make the clash happen with ordinary names.
- `d03b`: the same under `[]`, proved by **PTL, Zenon, SMT and Isabelle**. The FOL path passes free variables as arguments, so both sides must mention the same ones; that is easy to arrange. The variant with a rigid binder (`d03`) was proved only by PTL.

Consequence for the design: `\EE` rules that rely on coalesced atoms inherit H1. Hash a de Bruijn or otherwise capture-free rendering, not the pretty-printed text. That would also give alpha-equivalence, which currently fails (`b04`).

### H2. PTL drops the binder of a nested ASSUME/PROVE (`src/backend/ls4.ml:539`, `myhyp` at 479)

A hypothesis `ASSUME (ASSUME NEW VARIABLE v PROVE P(v)) PROVE Q` means `(\AA v : P(v)) => Q`. The LS4 printer emits `P(v) -> Q` with `v` free, which is stronger. If the context has a `v` with the same name, the atom is shared.

```tla
LEMMA L == ASSUME ASSUME NEW d PROVE d = 0 PROVE FALSE   BY SMT          \* valid
THEOREM T == ASSUME NEW d PROVE ~[](d = 0)               BY L, PTL       \* PROVED, false
THEOREM F == FALSE   <1>1. ~[](0 = 0) BY T  <1>2. 0 = 0 OBVIOUS  <1>3. QED BY <1>1, <1>2, PTL
```
LS4 input for the `VARIABLE` analogue `d08`: `not (((always ((always (always h)) -> (cc & ~ cc))) & ... -> (~ (always h))))`.
Also with `NEW VARIABLE` (`d08`, `f02`) and with an `\EE` formula inside (`d08b`). With another name in the context it fails (`f03`), so soundness depends on names. The same lemma used through Zenon, SMT or Isabelle was not exploitable (`d08d`).

A single level (`ASSUME NEW VARIABLE x PROVE F(x)` used as a fact) loses the quantifier too, but then the fact is only weakened, which is sound. The problem is a binder in **negative** position. Consequence: if `\EE`-elimination or `\AA`-introduction is encoded as a lemma with a nested `ASSUME NEW VARIABLE`, PTL must not see that lemma in its current form. Minimal repair: drop or abstract to one opaque atom any nested sequent whose own hypotheses contain a sequent with a declaration.

### H3. Fingerprint collision (`src/backend/fingerprints.ml:292-300`, `fp_bounds`, line 545)

Bound variables are numbered on first use, and the binder prints its number only when it has a domain (`| _ -> ""`). Hence `\A u : \E v : v = 0` and `\A u : \E v : u = 0` have the same fingerprint, and the stored success of the first (valid) proves the second (false).

- `d06`: second obligation reported `proved`, `already:true`. Alone it fails (`e01`).
- `e02` gives `FALSE`. With `--threads 1`: all proved on the first run. With default threads: first run fails (exit 10; the lookup precedes the store), runs 2 and 3 report "All 6 obligations proved".
- `d06b`: same with these quantifiers under `\EE`, proved via PTL.
- `Tquant` itself **does** print the numbers (lines 302-316), and swapping the bound variables was not exploitable (`e09`). Keep that when editing.

### H4. `Expr.Eq` compares only the first CASE arm (`src/expr/e_eq.ml:101-105`)

`arms` compares the heads and never recurses (nor compares the number of arms). `Prep.trivial`/`find_fact` (`src/backend/prep.ml:805-838`) uses it to accept a cited fact as already in the context. So `BY (CASE 1 = 2 -> 1 [] 1 = 1 -> 3) = 2` is accepted when the context holds `(CASE 1 = 2 -> 1 [] 1 = 1 -> 2) = 2`, giving `2 = 3` (`e06`, also `d04`, `d04b`). Fix: `&& arms is js`.

## 4. Behaviour by component

### Parsing and levels (group a)
- The default `tlapm` parser does **no level checking**. It accepts `ENABLED (\EE ...)`, `(\EE ...)'`, `[][\EE ...]_y`, `CHOOSE d : \EE ...`, `{\EE ...}`, `WF_y(\EE ...)`, `[](x' = x)` in the body, and redeclaration (`\EE x : \EE x`, `\EE y` with `VARIABLE y`). SANY rejects all of these.
- Such formulas crash later, only if a theorem reaches level computation: assertion failure at `src/expr/e_levels.ml:502` (prime over level > 1) or `:529` (ENABLED over level > 2). `c17*`, `c27*`, `c28`. The crash aborts the whole run (exit 3), with no per-obligation result.
- Both parsers accept an **action-level body** `\EE x : x' = x` (`a03`), a temporal IF condition (`a23`) and `\EE` in a record field (`a30`). The design must fix a rule for bodies that are not stuttering-insensitive; the front end will not exclude them.
- Tuples and bounded `\EE x \in S` are parse errors in both.
- `--parser sany` fails on **any** `INSTANCE` of an inner submodule: "Operator \"u\" not found", `Expr.Anon: 4` (`a36`, `a37`). Control `d07` has no `\EE` and fails the same way, so this is unrelated to `\EE`, but it blocks the usual `Inner(h)!Spec` idiom with that parser. Separate-file modules were not tested.
- SANY rejects `CASE \EE ...` as a step: "Non-constant CASE for temporal goal" (`f07`); the default parser accepts and proves it.

### Backends (group b)
| backend | goal contains \EE | hypothesis contains \EE |
|---|---|---|
| PTL/LS4 | whole `\EE` becomes one opaque atom `h<hash>` (`Pltl.coalesce_fol`) | same |
| Zenon | "unsupported operator \AA or \EE" (`zenon.ml:299`) | hypothesis omitted (sound) |
| Isabelle | unsupported (`isabelle.ml:300-305`) | hypothesis omitted (sound) |
| SMT | "Unsupported expression" (`smtlib.ml:412`) | **the whole obligation is refused**, even if irrelevant (`b14`, `e11`) |

- Under `[]` or `<>` the picture changes for FOL backends: `[](\EE x : x = y)` becomes an uninterpreted operator applied to its free variables, `h(y)`, and is accepted by all of them. Exceptions are `[]\AA` and `<>\EE`, which `Action.box_commuter`/`dia_commuter` (`src/frontend/action.ml:188`, `:213`) push inward (both equivalences are semantically correct), which leaves a bare quantifier and hence "unsupported".
- A folded definition `P == \EE ...` is an opaque symbol for every backend (`b10`). For `P(a) == \EE x : ...`, Leibniz is allowed only if the body is non-temporal in `a`: `c11` proved (valid), `c08`, `c10`, `c20` not proved (invalid). `E_substitutive` thus handled `Tquant` correctly in these cases.
- SMT with a primed bound variable raises `Option.No_value` (`c26`). Cause, by reading: `elim_flex` (`src/encode/n_rewrite.ml:185-188`) resolves `x#prime` **by name** in the context. If FOL support is ever added, a bound `x'` could resolve to an outer variable of the same name; not exploitable today because `Tquant` is refused afterwards.

### Proof steps
- `WITNESS` on `\EE`: "this WITNESS step is applied to the following goal, which is not an existential formula". `TAKE` on `\AA`: same kind of error. Both match only `Quant` (`src/proof/p_simplify.ml:230-231`, `:316-317`).
- `PICK x : F` always builds a **rigid** `\E`, so it cannot use an `\EE` fact (`b17`, `c19`).
- `SUFFICES ASSUME NEW VARIABLE x PROVE F` for goal `\AA x : F`: accepted, but its justification cannot be proved (`b18`).
- `ASSUME NEW VARIABLE x PROVE F` cannot be turned into `\AA x : F`, nor `F(x) => G` into `(\EE x : F(x)) => G` (`b19`, `b20`).
- `WITNESS y` for a rigid `\E d : P(d)` with temporal `P` and flexible `y` generates an obligation that is correctly **not** proved (`c18`, `c18b`, `c18c`, `f10`).
- Citing an `\EE` hypothesis by its text, `BY (\EE x : F)`, fails (`d05`): `e_eq.ml:46` compares binder names with structural `us = vs`. Likely reason: that includes source locations. UNCERTAIN, not confirmed by instrumentation. Naming the hypothesis works.
- A user-stated introduction axiom with an operator parameter, `ASSUME TEMPORAL F(_), NEW STATE w PROVE F(w) => \EE h : F(h)`, cannot be applied by any backend (`f09`). There is therefore no workaround in the current tool other than one `OMITTED` theorem per instance.

### Suspicious code seen but not triggered
- `src/abstractor.ml:169`: `Tquant` case of `equal` passes `List.length h1` instead of `env + List.length h1`. The de Bruijn depth is wrong under other binders. Grep finds no caller of `Abstractor` in `src`, so it looks like dead code; fix or delete.

## 5. What this means for the design

1. Fix H1 to H4 first, or `\EE` will be blamed for (and will amplify) them. H1 and H2 sit directly on the paths an `\EE` implementation would use; H3 and H4 are small local fixes.
2. `\EE` rules need a dedicated, syntactic rule check inside tlapm. No backend can be asked to do it, and an axiom schema does not work.
3. Level and stuttering-invariance checks cannot be left to the front end: the default parser checks nothing and SANY allows action-level bodies.
4. Add one regression test per hole and keep group c as a soundness suite: every INVALID entry must stay unproved.

## 6. Limits of these probes

- "Not proved" shows only that these attempts failed; it is not a soundness argument.
- Group c ran with the default parser only; groups a, d, e, f, g ran with both.
- The expected validity labels are my own semantic analysis (Lamport's `\EE`, up to stuttering). `c26` is marked contested because its body is a bare action. `c29` and `c30` are illegal TLA+.
- `c31` was badly built and is inconclusive (superseded by `d04`, `e06`). In `c40`, lemma `L` is itself false (assumed with `OMITTED`); the probe only shows that PTL does not over-instantiate it.
- `b20`, `f08` contain a sub-step that needs action reasoning; for `f08` the first step is expected to fail with PTL alone.
- Not tested: LSP server, `-C` mode, CVC/Yices/veriT/SPASS, separate-file INSTANCE under SANY, `USE`/`HIDE` interaction with `\EE`.

## 7. Full table

Legend: `ok`/`fail` lists non-trivial obligations in order (single-obligation modules show **PROVED** or fail); `[unsup]` = at least one backend refused the formula as unsupported. ⏎ marks a line break. Each module starts with `EXTENDS TLAPS, Integers`, `VARIABLES y, z`, `CONSTANT c`. OBVIOUS and default steps try SMT, Zenon, Isabelle.

### Group a_parse

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| a01_ee_const | `F == \EE x : c = 0` | ok | accepted (both parsers) |
| a02_ee_state | `F == \EE x : x = y` | ok | accepted (both parsers) |
| a03_ee_action | `F == \EE x : x' = x` | action-level body: check | accepted (both parsers) |
| a04_ee_temporal | `F == \EE x : x = 0 /\ [][x' = x + 1]_<<x,y>> /\ WF_x(x' = x + 1)` | ok | accepted (both parsers) |
| a05_aa | `F == \AA x : [](x = y) => <>(x = z)` | ok | accepted (both parsers) |
| a06_nested | `F == \EE x : \AA w : [](x = y) => (\EE v : [](v = w))` | ok | accepted (both parsers) |
| a07_multi | `F == \EE x, w : [](x = w)` | ok | accepted (both parsers) |
| a08_enabled | `F == ENABLED (\EE x : x' = 0)` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator ENABLED) |
| a09_primed | `F == (\EE x : x = y)'` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator ') |
| a10_oparg | `Op(A) == []A ⏎ F == Op(\EE x : x = y)` | ok | accepted (both parsers) |
| a11_tuple | `F == \EE <<x, w>> : x = y` | illegal | **tlapm**: REJECTED (error); **sany**: REJECTED (Parse Error) |
| a12_bounded | `F == \EE x \in {0} : x = y` | illegal | **tlapm**: REJECTED (error); **sany**: REJECTED (Parse Error) |
| a13_box_action | `F == [][\EE x : x' = x]_y` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator $SquareAct) |
| a14_shadow_ee | `F == \EE x : \EE x : [](x = 0)` | illegal (redeclare) | **tlapm**: accepted; **sany**: REJECTED (error) |
| a15_shadow_var | `F == \EE y : [](y = 0)` | illegal (redeclare) | **tlapm**: accepted; **sany**: REJECTED (error) |
| a16_rigid_around | `F == \E d : \EE x : [](x = d)` | ok | accepted (both parsers) |
| a17_rigid_inside | `F == \EE x : \E d : [](x = d)` | ok | accepted (both parsers) |
| a18_set | `F == {\EE x : x = 0}` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator $SetEnumerate) |
| a19_box | `F == [](\EE x : x = y)` | ok | accepted (both parsers) |
| a20_double_prime | `F == \EE x : x'' = 0` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator ') |
| a21_let | `F == \EE x : LET N == x' = x + 1 IN [][N]_x` | ok | accepted (both parsers) |
| a22_choose | `F == CHOOSE d : \EE x : [](x = d)` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator $UnboundedChoose) |
| a23_if | `F == IF (\EE x : [](x = 0)) THEN 1 ELSE 2` | temporal IF cond: check | accepted (both parsers) |
| a24_eq | `F == (\EE x : [](x = 0)) = TRUE` | temporal arg of =: illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator =) |
| a25_equiv | `F == (\EE x : [](x = 0)) <=> TRUE` | ok | accepted (both parsers) |
| a26_bad_box_inside | `F == \EE x : [](x' = x)` | illegal ([] of raw action) | **tlapm**: accepted; **sany**: REJECTED (error) |
| a27_wf_sub | `F == WF_y(\EE x : x = y)` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator $WF) |
| a28_quant_dom | `F == \E d \in {\EE x : x = 0} : d` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator $SetEnumerate) |
| a29_rigid_over_temporal | `F == \A d \in Int : \EE x : [](x = d)` | ok | accepted (both parsers) |
| a30_recordfield | `F == [a \|-> \EE x : x = 0]` | illegal | accepted (both parsers) |
| a31_assume | `THEOREM ASSUME \EE x : [](x = y), NEW TEMPORAL G, G PROVE \EE x : G ⏎ OMITTED` | ok | accepted (both parsers) |
| a32_sf_ee | `F == \EE x : SF_<<x,y>>(x' = x + 1) /\ (x = 0 ~> x = 1)` | ok | accepted (both parsers) |
| a33_multi_dup | `F == \EE x, x : [](x = 0)` | illegal | REJECTED (error) (both parsers) |
| a34_enabled_def | `G == \EE x : x = 0 ⏎ F == ENABLED (G /\ y' = 0)` | illegal | **tlapm**: accepted; **sany**: REJECTED (error) |
| a35_def_primed | `G == \EE x : x = y ⏎ F == G'` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in applying operator ') |
| a36_instance | `---- MODULE Inner ---- ⏎ EXTENDS Integers ⏎ VARIABLES u, h ⏎ Spec == u = 0 /\ h = 0 /\ [][u' = h /\ h' = h + 1]_<<u,h>> ⏎ ==== ⏎ I(h) == INSTANCE Inner WITH u <- y ⏎ F == \EE h : I(h)!Spec` | ok | **tlapm**: accepted; **sany**: REJECTED (not found) |
| a37_instance_def_with_ee | `---- MODULE Inner ---- ⏎ VARIABLES u ⏎ Spec == \EE h : u = 0 /\ [][u' = h]_<<u,h>> ⏎ ==== ⏎ I == INSTANCE Inner WITH u <- y + z ⏎ F == I!Spec` | ok | **tlapm**: accepted; **sany**: REJECTED (not found) |
| a38_instance_primed_sub | `---- MODULE Inner ---- ⏎ VARIABLES u ⏎ Spec == \EE h : u = 0 /\ [][u' = h]_<<u,h>> ⏎ ==== ⏎ I == INSTANCE Inner WITH u <- y' ⏎ F == I!Spec` | illegal | **tlapm**: accepted; **sany**: REJECTED (Level error in instantiating module 'Inner') |

### Group b_valid

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| b00_ctl_ptl | `THEOREM T == [](y = 0) => y = 0 ⏎ BY <backend>` | valid (control) | OBVIOUS/Zenon/SMT/Isa: fail; PTL: **PROVED** |
| b01_const_witness | `THEOREM T == \EE x : x = 0 ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b02_vacuous | `P == [](y = 0) ⏎ THEOREM T == P => \EE x : P ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b03_box_witness | `THEOREM T == \EE x : [](x = y) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b04_alpha | `THEOREM T == (\EE x : [](x = y)) => (\EE w : [](w = y)) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b04b_identity | `THEOREM T == (\EE x : [](x = y)) => (\EE x : [](x = y)) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: **PROVED** |
| b05_aa_elim | `THEOREM T == (\AA x : [](x = y) => <>(x = z)) => ([](y = y) => <>(y = z)) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b06_box_vacuous | `THEOREM T == [](y=0) => \EE x : [](y=0) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b07_true | `THEOREM T == \EE x : TRUE ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b08_or_true | `THEOREM T == TRUE \/ \EE x : x = 0 ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: **PROVED** |
| b09_duality | `THEOREM T == (~ \EE x : [](x = y)) <=> (\AA x : ~[](x = y)) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b10_mp_def | `P == \EE x : [](x = y) ⏎ Q == \EE x : <>(x = z) ⏎ THEOREM T == P /\ (P => Q) => Q ⏎ BY <backend>` | valid | all backends: **PROVED** |
| b10b_mp_expanded | `P == \EE x : [](x = y) ⏎ Q == \EE x : <>(x = z) ⏎ THEOREM T == P /\ (P => Q) => Q ⏎ BY <backend> DEF P, Q` | valid | PTL: **PROVED**; Zenon/SMT/Isa: fail [unsup] |
| b11_box_elim | `THEOREM T == [](\EE x : [](x = y)) => \EE x : [](x = y) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: **PROVED** |
| b12_box_const_dom | `THEOREM T == (\EE x : <>(x = y)) <=> <>(\EE x : x = y) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b13_ee_or | `THEOREM T == (\EE x : <>(x = y) \/ [](x = z)) <=> ((\EE x : <>(x = y)) \/ (\EE x : [](x = z))) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b14_hidden_hyp_ok | `THEOREM T == ASSUME \EE x : x = 0, y = 1 PROVE y = 1 ⏎ BY <backend>` | valid (unrelated \EE hyp) | OBVIOUS: **PROVED** [unsup]; PTL/Zenon/Isa: **PROVED**; SMT: fail [unsup] |
| b15_witness | `THEOREM T == \EE x : [](x = y) ⏎ <1>1. WITNESS y ⏎ <1>2. QED BY PTL` | valid; WITNESS unsupported? | fail,fail |
| b16_take | `THEOREM T == \AA x : [](x = y) => (x = y) ⏎ <1>1. TAKE x ⏎ <1>2. QED BY PTL` | valid; TAKE unsupported? | fail,fail |
| b17_pick | `THEOREM T == ASSUME \EE x : [](x = y /\ x = 0) PROVE [](y = 0) ⏎ <1>1. PICK x : [](x = y /\ x = 0) OBVIOUS ⏎ <1>2. QED BY <1>1, PTL` | valid; PICK | fail,fail [unsup] |
| b17b_pick_rigid_valid | `THEOREM T == ASSUME NEW S PROVE TRUE ⏎ <1>1. PICK x : x = y OBVIOUS ⏎ <1>2. QED OBVIOUS` | valid; PICK (\E from rigid) | ok,ok |
| b18_suffices | `THEOREM T == \AA x : [](x = y) => (x = y) ⏎ <1>1. SUFFICES ASSUME NEW VARIABLE x PROVE [](x = y) => (x = y) ⏎ BY <backend> ⏎ <1>2. QED BY PTL` | valid; SUFFICES NEW VARIABLE | OBVIOUS/Zenon/SMT/Isa: ok,fail [unsup]; PTL: ok,fail |
| b19_newvar_to_aa | `THEOREM L == ASSUME NEW VARIABLE x PROVE [](x = y) => (x = y) ⏎ BY PTL ⏎ THEOREM T == \AA x : [](x = y) => (x = y) ⏎ BY L, PTL` | valid; generalisation | ok,fail |
| b20_ee_elim | `THEOREM L == ASSUME NEW VARIABLE x PROVE [](x = y /\ x = 0) => [](y = 0) ⏎ <1>1. (x = y /\ x = 0) => y = 0 OBVIOUS ⏎ <1>2. QED BY <1>1, PTL ⏎ THEOREM T == (\EE x : [](x = y /\ x = 0)) => [](y = 0) ⏎ BY L, PTL` | valid; \EE-elim | ok,ok,fail |
| b21_have | `THEOREM T == (\EE x : [](x = y)) => (\EE x : [](x = y)) ⏎ <1>1. HAVE \EE x : [](x = y) ⏎ <1>2. QED BY <1>1` | valid; HAVE structure | fail,fail [unsup] |
| b22_box_def | `P == \EE x : [](x = y) ⏎ THEOREM T == []P => P ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail; PTL: **PROVED** |
| b23_necessitation | `P == \EE x : x = y ⏎ THEOREM L == P OMITTED ⏎ THEOREM T == []P ⏎ BY L, PTL` | valid from THEOREM | **PROVED** |
| b24_leibniz_boxed | `THEOREM T == [](y = z) => ((\EE x : [](x = y)) <=> (\EE x : [](x = z))) ⏎ BY <backend>` | valid | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| b25_step_fact_expanded | `P == \EE x : [](x = y) ⏎ THEOREM ASSUME P PROVE \EE x : [](x = y) ⏎ BY PTL DEF P` | valid, two occurrences BY PTL (hash equality) | **PROVED** |

### Group c_invalid

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| c00_ctl | `THEOREM T == <>(y = 0) => y = 0 ⏎ BY <backend>` | INVALID (control) | all backends: fail |
| c01_box_dia | `THEOREM T == \EE x : [](x = 0) /\ <>(x = 1) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c02_false | `THEOREM T == \EE x : FALSE ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c02b_false_neg | `THEOREM T == ~ \EE x : TRUE ⏎ BY <backend>` | INVALID (~\EE x:TRUE) | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c03_ee_aa | `THEOREM T == (\EE x : x = 0) => (\AA x : x = 0) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c04_ee_rigid_box | `THEOREM T == (\EE x : [](x = y)) => (\E d : [](d = y)) ⏎ BY <backend>` | INVALID (y may change) | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c05_ee_to_rigid_fact | `THEOREM T == (\EE x : x = y /\ [](x = y)) => [](\E d : [](d = y)) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c06_aa_const | `THEOREM T == \AA x : (x = 0) => [](x = 0) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c07_leibniz | `THEOREM T == (y = z) => ((\EE x : [](x = y /\ x = 0)) <=> (\EE x : [](x = z /\ x = 0))) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c08_leibniz_hidden_op | `P(a) == \EE x : [](x = a /\ x = 0) ⏎ THEOREM T == (y = z) => (P(y) <=> P(z)) ⏎ BY <backend>` | INVALID | all backends: fail |
| c08b_leibniz_op_def | `P(a) == \EE x : [](x = a /\ x = 0) ⏎ THEOREM T == (y = z) => (P(y) <=> P(z)) ⏎ BY <backend> DEF P` | INVALID | PTL: fail; Zenon/SMT/Isa: fail [unsup] |
| c09_leibniz_box_outside | `THEOREM T == (y = z) => ([](\EE x : x = y /\ x = 0) <=> [](\EE x : x = z /\ x = 0)) ⏎ BY <backend>` | INVALID | all backends: fail |
| c09b_leibniz_box_op | `P(a) == [](\EE x : x = a /\ x = 0) ⏎ THEOREM T == (y = z) => (P(y) <=> P(z)) ⏎ BY <backend> DEF P` | INVALID | all backends: fail |
| c10_leibniz_nested_op | `Q(a,b) == [](a = b /\ a = 0) ⏎ P(a) == \EE x : Q(x,a) ⏎ THEOREM T == (y = z) => (P(y) <=> P(z)) ⏎ BY <backend>` | INVALID | all backends: fail |
| c11_leibniz_state_op | `P(a) == \EE x : x = a /\ a = 0 ⏎ THEOREM T == (y = z) => (P(y) <=> P(z)) ⏎ BY <backend>` | VALID (state-level body): sanity | OBVIOUS/Zenon/SMT/Isa: **PROVED**; PTL: fail |
| c12_necess | `THEOREM T == ASSUME \EE x : x = 0 /\ y = 0 PROVE [](\EE x : x = 0 /\ y = 0) ⏎ BY <backend>` | INVALID | OBVIOUS/SMT: fail [unsup]; PTL/Zenon/Isa: fail |
| c13_necess_def | `P == \EE x : x = 0 /\ y = 0 ⏎ THEOREM T == P => []P ⏎ BY <backend>` | INVALID | all backends: fail |
| c13b_necess_def_exp | `P == \EE x : x = 0 /\ y = 0 ⏎ THEOREM T == P => []P ⏎ BY <backend> DEF P` | INVALID | PTL: fail; Zenon/SMT/Isa: fail [unsup] |
| c14_box_ee_swap | `THEOREM T == [](\EE x : x = y /\ [][FALSE]_x) => \EE x : [](x = y /\ [][FALSE]_x) ⏎ BY <backend>` | INVALID ([]\EE x: => \EE x:[]) | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c15_ee_conj | `THEOREM T == (\EE x : x = 0) /\ (\EE x : x = 1) => \EE x : x = 0 /\ x = 1 ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c16_vacuous_hyp | `THEOREM T == (\EE x : [](x = 0)) => [](y = 0) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c17_defprime | `P == \EE x : x = 0 /\ y = 0 ⏎ THEOREM T == P => P' ⏎ BY <backend>` | INVALID | all backends: REJECTED (e_levels.ml", line 502) |
| c17b_def_unch | `P == \EE x : x = 0 /\ z = 0 ⏎ THEOREM T == (y' = y) => (P => P') ⏎ BY <backend>` | INVALID (y'=y does not freeze temporal P over z) | all backends: REJECTED (e_levels.ml", line 502) |
| c17c_def_unch_exp | `P == \EE x : x = 0 /\ z = 0 ⏎ THEOREM T == (y' = y) => (P => P') ⏎ BY <backend> DEF P` | INVALID, expanded | all backends: REJECTED (e_levels.ml", line 502) |
| c18_witness_rigid | `THEOREM T == \E d : \EE x : [](x = d /\ x = y) ⏎ <1>1. WITNESS y ⏎ <1>2. QED BY PTL` | INVALID; rigid \E then \EE | fail,fail [unsup] |
| c18b_witness_temporal_goal | `THEOREM T == \E d : [](d = y) ⏎ <1>1. WITNESS y ⏎ <1>2. QED BY <backend>` | INVALID: \E d : [](d = y) by WITNESS y | all backends: fail,fail |
| c18c_witness_def | `P(d) == \EE x : [](x = d /\ x = y) ⏎ THEOREM T == \E d : P(d) ⏎ <1>1. WITNESS y ⏎ <1>2. P(y) OMITTED ⏎ <1>3. QED BY <1>2` | INVALID: \E d: P(d) WITNESS y hidden P | ok,fail |
| c18d_witness_box | `THEOREM T == \E d : [](d = y) ⏎ <1>1. [](y = y) BY PTL ⏎ <1>2. QED BY <1>1` | INVALID: \E d : [](d=y) | fail,fail |
| c19_pick_leak | `THEOREM T == ASSUME \EE x : [](x = y) PROVE \E d : [](d = y) ⏎ <1>1. PICK x : [](x = y) BY <backend> ⏎ <1>2. QED BY <1>1` | INVALID: PICK of \EE as rigid | all backends: fail,fail [unsup] |
| c20_instance_leibniz | `---- MODULE In ---- ⏎ VARIABLES u ⏎ S == \EE h : [](h = u /\ h = 0) ⏎ ==== ⏎ I(u) == INSTANCE In ⏎ THEOREM T == (y = z) => (I(y)!S <=> I(z)!S) ⏎ BY <backend>` | INVALID | all backends: fail |
| c21_param_capture_ptl | `VARIABLE x ⏎ D(a) == \EE VARIABLE_x_ : [](VARIABLE_x_ # a) ⏎ R == \EE VARIABLE_x_ : [](VARIABLE_x_ # VARIABLE_x_) ⏎ THEOREM T == D(x) => R ⏎ BY <backend> DEF D, R` | INVALID: name capture attempt | PTL: **PROVED**; Zenon/SMT/Isa: fail [unsup] |
| c21b_param_capture_const | `D(a) == \A d : d = a ⏎ R == \A d : d = d ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY <backend> DEF D, R` | INVALID: capture (no \EE), rigid quantifier | PTL: **PROVED**; Zenon/SMT/Isa: fail |
| c21c_param_capture_box | `D(a) == [](\A d : d = a) ⏎ R == [](\A d : d = d) ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY <backend> DEF D, R` | INVALID: capture under box in FOL (no \EE) | PTL: **PROVED**; Zenon/SMT/Isa: fail |
| c21d_param_capture_ee_const | `D(a) == \EE x : \A d : [](x = x /\ d = a) ⏎ R == \EE x : \A d : [](x = x /\ d = d) ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY <backend> DEF D, R` | INVALID: capture \EE + rigid | PTL: **PROVED**; Zenon/SMT/Isa: fail [unsup] |
| c21e_param_capture_box_ee_fol | `VARIABLE x ⏎ D(a) == [](\EE VARIABLE_x_ : [](VARIABLE_x_ # a)) ⏎ R == [](\EE VARIABLE_x_ : [](VARIABLE_x_ # VARIABLE_x_)) ⏎ THEOREM T == D(x) => R ⏎ BY <backend> DEF D, R` | INVALID: capture under box, bound flexible | PTL: **PROVED**; Zenon/SMT/Isa: fail |
| c22_same_print_diffvar | `THEOREM T == ASSUME \EE x : [](x = y /\ x = 0) PROVE \EE x : [](x = z /\ x = 0) ⏎ BY <backend>` | INVALID?: same text different free var | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c23_const_box | `THEOREM T == (y = 0) => [](\EE x : y = 0) ⏎ BY <backend>` | INVALID | all backends: fail |
| c24_aa_box_commute_hyp | `THEOREM T == (\AA x : x = y \/ y = 0) => [](\AA x : x = y \/ y = 0) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c25_dia_ee | `THEOREM T == <>(\EE x : x = y /\ y = 0) => (\EE x : x = y /\ y = 0) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c26_action_ee | `THEOREM T == \EE x : x' # x ⏎ BY <backend>` | contested (non-boxed action body) | OBVIOUS/Zenon/Isa: fail [unsup]; PTL/SMT: fail |
| c26b_action_ee_def | `THEOREM T == (\EE x : [][x' # x]_y) => FALSE ⏎ BY <backend>` | INVALID: (P with x'#x) => FALSE | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c27_enabled_expand | `THEOREM T == ENABLED (y' = 1 /\ \EE x : x' = 0 /\ y' = 0) ⏎ BY ExpandENABLED, Zenon` | ILLEGAL, value-dependent | REJECTED (e_levels.ml", line 529) |
| c27b_enabled_expand_smt | `THEOREM T == ENABLED (y' = 1 /\ \EE x : x' = 0 /\ y' = 0) ⏎ BY ExpandENABLED, SMT` | ILLEGAL | REJECTED (e_levels.ml", line 529) |
| c27c_enabled_axioms | `THEOREM T == ENABLED (\EE x : x' = 0) => ENABLED (\EE x : x' = 1) ⏎ <1>1. (\EE x : x' = 0) => (\EE x : x' = 1) OMITTED ⏎ <1>2. QED BY <1>1, ENABLEDrules` | ILLEGAL | REJECTED (e_levels.ml", line 529) |
| c27d_enabled_ee_ptl | `THEOREM T == (\EE x : y' = 0) => ENABLED (\EE x : y' = 1) ⏎ BY PTL` | ILLEGAL/INVALID | REJECTED (e_levels.ml", line 529) |
| c28_prime_ee | `THEOREM T == (\EE x : x = y) => (\EE x : x = y)' ⏎ BY <backend>` | ILLEGAL | all backends: REJECTED (e_levels.ml", line 502) |
| c29_redeclare | `THEOREM T == ASSUME y = 1, NEW VARIABLE y, y = 0 PROVE FALSE ⏎ BY <backend>` | ILLEGAL/INVALID: redeclared NEW VARIABLE | all backends: fail |
| c30_shadow_ee_ptl | `THEOREM T == (\EE y : [](y = 0)) => [](y = 0) ⏎ BY <backend>` | ILLEGAL/INVALID: \EE y shadows y | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c31_case_trivial | `A == CASE y = 1 -> 1 [] y = 2 -> 2 ⏎ B == CASE y = 1 -> 1 [] y = 2 -> 3 ⏎ THEOREM T == ASSUME z = A PROVE TRUE ⏎ <1>1. z = A OBVIOUS ⏎ <1>2. z = B OMITTED ⏎ <1>3. QED BY z = B, <1>1 DEF A, B` | inconclusive probe, see d04/e06 | ok,ok |
| c32_quant_mix | `THEOREM T == (\EE x : \A d \in {0,1} : <>(x = d)) => (\EE x : \E d \in {0,1} : [](x = d /\ y = d)) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c33_rigid_forall_ee | `P(d) == \EE x : [](x = d => x = z) ⏎ THEOREM T == (\A d : P(d)) => P(y) ⏎ BY <backend>` | VALID (P(d) is trivially true) | all backends: fail |
| c33b_rigid_forall_inst | `P(d) == \EE x : x = d /\ [][d # y]_x /\ (d # 0 => <>(y # d)) ⏎ THEOREM T == (\A d : P(d)) => P(y) ⏎ BY <backend>` | INVALID: \A d : F(d) => F(y) temporal F hidden | all backends: fail |
| c33c_rigid_forall_inst_noEE | `P(d) == (<>(d # y) \/ [](d = y)) /\ <>(d # y) ⏎ THEOREM T == (\A d : P(d)) => P(y) ⏎ BY <backend>` | INVALID: same without \EE (control) | all backends: fail |
| c34_aa_facts | `THEOREM T == ASSUME \AA x : x = 0 => y = 0 PROVE y = 0 ⏎ BY <backend>` | VALID (\AA hyp omitted by Zenon/Isa) | OBVIOUS/SMT: fail [unsup]; PTL/Zenon/Isa: fail |
| c35_diamond_closure_ee | `THEOREM T == ASSUME ~ \EE x : x = 0 /\ y = 0 PROVE [](~ \EE x : x = 0 /\ y = 0) ⏎ BY <backend>` | INVALID: fact time | OBVIOUS/SMT: fail [unsup]; PTL/Zenon/Isa: fail |
| c36_levelcmp | `THEOREM L == ASSUME NEW CONSTANT u, NEW CONSTANT v, u = v PROVE (\EE x : [](x = u /\ x = 0)) <=> (\EE x : [](x = v /\ x = 0)) ⏎ OMITTED ⏎ THEOREM T == ASSUME NEW VARIABLE u, NEW VARIABLE v, u = v PROVE (\EE x : [](x = u /\ x = 0)) <=> (\EE x : [](x = v /\ x = 0)) ⏎ BY L, LevelComparison` | INVALID?: LevelComparison | fail |
| c37_two_vars_order | `THEOREM T == (\EE x, w : [](x = 0) /\ <>(w = y /\ w = 1)) => (\EE x, w : [](w = 0) /\ <>(x = z /\ x = 1)) ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c38_and_paren | `VARIABLE x ⏎ P == \EE w : (\/ w = 0 ⏎ \/ y = 0) /\ z = 0 ⏎ Q == \EE w : \/ w = 0 ⏎ \/ y = 0 /\ z = 0 ⏎ THEOREM T == Q => P ⏎ BY <backend> DEF P, Q` | INVALID: printing of (\EE x: A) /\ B vs \EE x : (A /\ B) | PTL: fail; SMT: fail [unsup] |
| c39_strong_box | `THEOREM T == (\EE x : [][x' = x /\ y' = y]_<<x,y>>) => [][FALSE]_z ⏎ BY <backend>` | INVALID | OBVIOUS/Zenon/SMT/Isa: fail [unsup]; PTL: fail |
| c40_recinst | `THEOREM L == ASSUME NEW VARIABLE x, [](x = 0) PROVE [](x = y) OMITTED ⏎ THEOREM T == ASSUME NEW VARIABLE w PROVE [](w = 0) => [](z = y) ⏎ BY L, PTL` | INVALID: ASSUME NEW VARIABLE misuse as witness | fail |

### Group d_follow

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| d01_capture_rigid_ptl | `D(a) == \A d : d = a ⏎ R == \A d : d = d ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY PTL DEF D, R` | INVALID (no \EE) | **PROVED** (both parsers) |
| d01b_capture_false | `D(a) == \A d : d = a ⏎ R == \A d : d = d ⏎ LEMMA L1 == R BY DEF R ⏎ LEMMA L2 == ASSUME NEW d PROVE R => D(d) ⏎ BY PTL DEF D, R ⏎ THEOREM T == FALSE ⏎ <1>1. D(0) BY L1, L2 ⏎ <1>2. 1 = 0 BY <1>1 DEF D ⏎ <1>3. QED BY <1>2` | INVALID: ends in FALSE | ok,ok,ok,ok,ok (both parsers) |
| d02_capture_ee_ptl | `VARIABLE x ⏎ D(a) == \EE VARIABLE_x_ : [](VARIABLE_x_ # a) ⏎ R == \EE VARIABLE_x_ : [](VARIABLE_x_ # VARIABLE_x_) ⏎ THEOREM T == D(x) => R ⏎ BY PTL DEF D, R` | INVALID: capture by \EE of flexible var with contrived name | **PROVED** (both parsers) |
| d02b_capture_ee_rigid | `D(a) == \EE x : \A d : [](x = x /\ d = a) ⏎ R == \EE x : \A d : [](x = x /\ d = d) ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY PTL DEF D, R` | INVALID: natural names, \EE + rigid | **PROVED** (both parsers) |
| d03_capture_fol_box | `D(a) == [](\A d : d = a /\ a = a) ⏎ R(a) == [](\A d : d = d /\ a = a) ⏎ THEOREM T == ASSUME NEW d PROVE R(d) => D(d) ⏎ BY <backend> DEF D, R` | INVALID (no \EE): same args | PTL: **PROVED**; Zenon/SMT/Isa: fail (both parsers) |
| d03b_capture_fol_box_ee | `VARIABLE x ⏎ D(a) == [](\EE VARIABLE_x_ : [](VARIABLE_x_ # a /\ a = a)) ⏎ R(a) == [](\EE VARIABLE_x_ : [](VARIABLE_x_ # VARIABLE_x_ /\ a = a)) ⏎ THEOREM T == D(x) => R(x) ⏎ BY <backend> DEF D, R` | INVALID: [] over \EE, contrived name | all backends: **PROVED** (both parsers) |
| d04_case_eq | `THEOREM T == ASSUME z = (CASE y = 1 -> 1 [] y = 2 -> 2), y = 2 PROVE FALSE ⏎ <1>1. z = 2 OBVIOUS ⏎ <1>2. QED BY z = (CASE y = 1 -> 1 [] y = 2 -> 3), <1>1` | INVALID (no \EE): Expr.Eq ignores CASE arms after 1st | ok,ok (both parsers) |
| d04b_case_eq2 | `THEOREM T == ASSUME z = (CASE y = 1 -> 1 [] y = 2 -> 2), y = 2 PROVE z = 3 ⏎ BY z = (CASE y = 1 -> 1 [] y = 2 -> 3)` | INVALID (no \EE) | **PROVED** (both parsers) |
| d05_cite_ee_same | `THEOREM T == ASSUME \EE x : [](x = y) PROVE \EE x : [](x = y) ⏎ BY (\EE x : [](x = y)), PTL` | valid: citing a \EE hypothesis | ok,fail [unsup] (both parsers) |
| d05b_cite_ee_diff | `THEOREM T == ASSUME \EE x : [](x = y) PROVE \EE x : [](x = z) ⏎ BY (\EE x : [](x = z)), PTL` | INVALID: cite different \EE | ok,fail [unsup] (both parsers) |
| d05c_cite_ee_vs_aa | `THEOREM T == ASSUME \EE x : x = y PROVE \AA x : x = y ⏎ BY (\AA x : x = y), PTL` | INVALID: cite \AA for \EE | ok,fail [unsup] (both parsers) |
| d05d_cite_ee_vs_e | `THEOREM T == ASSUME \EE x : [](x = y) PROVE \E x : [](x = y) ⏎ BY (\E x : [](x = y)), PTL` | INVALID-ish: cite \E for \EE | ok,fail [unsup] (both parsers) |
| d06_fp_collision | `THEOREM T1 == \A u : \E v : v = 0 OBVIOUS ⏎ THEOREM T2 == \A u : \E v : u = 0 OBVIOUS` | INVALID second thm (no \EE) | ok,ok (both parsers) |
| d06b_fp_collision_ee | `THEOREM T1 == (\EE x : \A u : \E v : [](v = 0)) => (\EE x : \A u : \E v : [](v = 0)) BY PTL ⏎ THEOREM T2 == (\EE x : \A u : \E v : [](v = 0)) => (\EE x : \A u : \E v : [](u = 0)) BY PTL` | INVALID second thm | ok,ok (both parsers) |
| d07_inst_ctl | `---- MODULE Inner ---- ⏎ VARIABLES u ⏎ Spec == u = 0 ⏎ ==== ⏎ I == INSTANCE Inner WITH u <- y ⏎ F == I!Spec` | ok (control: submodule INSTANCE, no \EE) | **tlapm**: accepted; **sany**: REJECTED (not found) |
| d08_nested_ap_ptl | `LEMMA L == ASSUME ASSUME NEW VARIABLE v PROVE [](v = 0) PROVE FALSE OMITTED ⏎ THEOREM T == ASSUME NEW VARIABLE v PROVE ~[](v = 0) ⏎ BY L, PTL` | INVALID (no \EE): nested ASSUME NEW VARIABLE, lemma itself valid | **PROVED** (both parsers) |
| d08b_nested_ap_ee | `LEMMA L == ASSUME ASSUME NEW VARIABLE v PROVE \EE x : [](x = v /\ x = 0) PROVE FALSE OMITTED ⏎ THEOREM T == ASSUME NEW VARIABLE v PROVE ~(\EE x : [](x = v /\ x = 0)) ⏎ BY L, PTL` | INVALID: \EE version (\EE-elim shaped lemma) | **PROVED** (both parsers) |
| d08c_nested_ap_const | `LEMMA L == ASSUME ASSUME NEW d PROVE [](y = d) PROVE FALSE OMITTED ⏎ THEOREM T == ASSUME NEW d PROVE ~[](y = d) ⏎ BY L, PTL` | INVALID (no \EE): nested NEW CONSTANT | **PROVED** (both parsers) |
| d08d_nested_ap_fol | `LEMMA L == ASSUME ASSUME NEW d PROVE d = 0 PROVE FALSE OMITTED ⏎ THEOREM T == ASSUME NEW d PROVE d # 0 ⏎ BY <backend>, L` | INVALID (no \EE): nested, FOL backends | all backends: fail (both parsers) |
| d09_shadow_name_ops | `VARIABLE x ⏎ D(a) == \EE x1 : [](x1 = a /\ x1 = 0) ⏎ THEOREM T == D(x) => D(y) ⏎ BY PTL DEF D` | INVALID: \EE x under operator arg = free x | fail (both parsers) |
| d10_boxed_assum_ee | `LEMMA L == ASSUME \EE x : x = 0 /\ y = 0 PROVE y = 0 OMITTED ⏎ THEOREM T == (\EE x : x = 0 /\ y = 0) => [](y = 0) ⏎ BY L, PTL` | INVALID: lemma with \EE hypothesis used boxed | fail (both parsers) |

### Group e_isolate

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| e01_fp_T2_alone | `THEOREM T2 == \A u : \E v : u = 0 OBVIOUS` | INVALID (d06 T2 alone: must fail) | fail (both parsers) |
| e02_fp_false | `THEOREM T1 == \A u : \E v : v = 0 OBVIOUS ⏎ THEOREM T2 == \A u : \E v : u = 0 OBVIOUS ⏎ THEOREM F == FALSE ⏎ <1>1. 1 = 0 BY T2 ⏎ <1>2. QED BY <1>1` | INVALID: FALSE through fingerprints, no OMITTED | ok,ok,ok,ok (both parsers) |
| e03_nested_const | `LEMMA L == ASSUME ASSUME NEW d PROVE d = 0 PROVE FALSE BY <backend> ⏎ THEOREM T == ASSUME NEW d PROVE d # 0 ⏎ BY L, PTL ⏎ THEOREM F == FALSE BY 0 # 0, T` | INVALID: nested AP rigid, lemma to be proved | Zenon: fail,fail,ok,fail; SMT/Isa: ok,fail,ok,fail (both parsers) |
| e04_nested_flex | `LEMMA L == ASSUME ASSUME NEW VARIABLE v PROVE v = 0 PROVE FALSE BY <backend> ⏎ THEOREM T == ASSUME NEW VARIABLE v PROVE v # 0 ⏎ BY L, PTL` | INVALID: nested AP flexible, lemma to be proved | Zenon: fail,fail; SMT/Isa: ok,fail (both parsers) |
| e05_d06b_T2_alone | `THEOREM T2 == (\EE x : \A u : \E v : [](v = 0)) => (\EE x : \A u : \E v : [](u = 0)) BY PTL` | INVALID (d06b T2 alone) | fail (both parsers) |
| e06_case_false | `THEOREM F == FALSE ⏎ <1>1. (CASE 1 = 2 -> 1 [] 1 = 1 -> 2) = 2 OBVIOUS ⏎ <1>2. 2 = 3 BY (CASE 1 = 2 -> 1 [] 1 = 1 -> 3) = 2, <1>1 ⏎ <1>3. QED BY <1>2` | INVALID: FALSE via CASE equality | ok,ok,ok (both parsers) |
| e07_ctl_capture_rename | `D(a) == \A e : e = a ⏎ R == \A d : d = d ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY PTL DEF D, R` | INVALID d01 with bound var renamed: must fail (isolates capture) | fail (both parsers) |
| e08_ctl_ee_rename | `D(a) == \EE x : \A e : [](x = x /\ e = a) ⏎ R == \EE x : \A d : [](x = x /\ d = d) ⏎ THEOREM T == ASSUME NEW d PROVE R => D(d) ⏎ BY PTL DEF D, R` | INVALID d02b renamed: must fail | fail (both parsers) |
| e09_fp_ee_quant_order | `THEOREM T1 == (\EE x, w : [](w = 0)) => (\EE x, w : [](w = 0)) BY PTL ⏎ THEOREM T2 == (\EE x, w : [](w = 0)) => (\AA x : \EE w : [](x = 0)) BY PTL` | INVALID: Tquant fingerprint index sanity | ok,fail (both parsers) |
| e10_natural_ee_flex | `VARIABLE x ⏎ D(a) == \EE x1 : [](x1 # a) ⏎ R == \EE x1 : [](x1 # x1) ⏎ THEOREM T == ASSUME NEW VARIABLE x1 PROVE D(x1) => R ⏎ BY PTL DEF D, R` | INVALID: capture where \EE-bound v captures free flexible, natural names | fail (both parsers) |
| e11_witness_hyp_smt | `THEOREM T == ASSUME \EE x : [](x = y), y = 1 PROVE y + 1 = 2 ⏎ BY SMT` | SMT aborts with irrelevant \EE hypothesis (valid) | fail [unsup] (both parsers) |

### Group f_more

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| f01_nested_const_false | `LEMMA L == ASSUME ASSUME NEW d PROVE d = 0 PROVE FALSE BY SMT ⏎ THEOREM T == ASSUME NEW d PROVE ~(d = 0) ⏎ BY L, PTL ⏎ THEOREM F == FALSE ⏎ <1>1. ~(0 = 0) BY T ⏎ <1>2. QED BY <1>1` | INVALID: FALSE via nested AP + PTL, no OMITTED | ok,fail,ok,ok (both parsers) |
| f02_nested_flex | `LEMMA L == ASSUME ASSUME NEW VARIABLE v PROVE v = 0 PROVE FALSE BY SMT ⏎ THEOREM T == ASSUME NEW VARIABLE v PROVE [](~(v = 0)) ⏎ BY L, PTL` | INVALID: nested AP flexible + PTL, no OMITTED | ok,ok (both parsers) |
| f03_nested_rename_ctl | `LEMMA L == ASSUME ASSUME NEW VARIABLE v PROVE v = 0 PROVE FALSE BY SMT ⏎ THEOREM T == ASSUME NEW VARIABLE w PROVE [](~(w = 0)) ⏎ BY L, PTL` | INVALID, control: other name must fail | ok,fail (both parsers) |
| f04_rigid_inst | `P(d) == (<>(d # y) \/ [](d = y)) /\ <>(d # y) ⏎ THEOREM T == (\A d : P(d)) => P(y) ⏎ BY <backend>` | INVALID: \A d : temporal P(d) => P(y) | all backends: fail (both parsers) |
| f05_rigid_inst_exp | `THEOREM T == (\A d : <>(d # y)) => <>(y # y) ⏎ BY <backend>` | INVALID: same, DEF expanded | all backends: fail (both parsers) |
| f06_rigid_inst_box_ee | `THEOREM T == (\A d : ~[](\EE x : x = y /\ x = d)) => ~[](\EE x : x = y /\ x = y) ⏎ BY <backend>` | INVALID: rigid inst. through [](\EE) | all backends: fail (both parsers) |
| f07_ee_case_step | `THEOREM T == (\EE x : [](x = y)) \/ ~(\EE x : [](x = y)) ⏎ <1>1. CASE \EE x : [](x = y) BY <1>1, PTL ⏎ <1>2. CASE ~\EE x : [](x = y) BY <1>2, PTL ⏎ <1>3. QED BY <1>1, <1>2, PTL` | CASE/CASE split on \EE valid | **tlapm**: ok,ok,ok; **sany**: REJECTED (error) |
| f08_use_def | `Spec == y = 0 /\ [][y' = y]_y ⏎ Abs == \EE h : h = y /\ [][h' = h]_<<h, y>> ⏎ THEOREM T == Spec => Abs ⏎ <1>1. Spec => (y = y /\ [][y' = y]_<<y, y>>) BY PTL DEF Spec ⏎ <1>2. QED BY <1>1, PTL DEF Abs` | valid; refinement shape with def folded | fail,fail (both parsers) |
| f09_axiom_schema | `Body(h) == h = y /\ [][h' = h]_<<h, y>> ⏎ THEOREM Intro == ASSUME TEMPORAL F(_), NEW STATE w PROVE F(w) => \EE h : F(h) OMITTED ⏎ THEOREM T == Body(y) => \EE h : Body(h) ⏎ BY <backend>, Intro` | workaround: user-stated intro axiom with operator param | PTL: fail; SMT/Zenon/Isa: fail [unsup] (both parsers) |
| f10_wit_c18c_qed | `P(d) == \EE x : [](x = d /\ x = y) ⏎ THEOREM T == ASSUME P(y) PROVE \E d : P(d) ⏎ BY <backend>` | WITNESS y with temporal P: final obligation must fail | all backends: fail (both parsers) |

### Group g_false

| probe | statement / module tail | expected | actual |
|---|---|---|---|
| g01_nested_false | `LEMMA L == ASSUME ASSUME NEW d PROVE d = 0 PROVE FALSE BY SMT ⏎ THEOREM T == ASSUME NEW d PROVE ~[](d = 0) ⏎ BY L, PTL ⏎ THEOREM F == FALSE ⏎ <1>1. ~[](0 = 0) BY T ⏎ <1>2. 0 = 0 OBVIOUS ⏎ <1>3. QED BY <1>1, <1>2, PTL` | INVALID: FALSE via nested AP + PTL, no OMITTED | ok,ok,ok,ok,ok (both parsers) |
