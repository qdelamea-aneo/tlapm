# WP-A verification review (branch ee/wpA-atoms-sequents, head 26c20a99)

Verdict: **REJECT** (small, local fixes needed; the naming scheme itself held up).

Three groups of false theorems are still proved by the patched tool. All three are also proved by base (none is a
regression), but each is inside the package scope (A1, A3, A4), and the report states the opposite for two of them.

All reproductions: `/home/user/ee-work/verify/wpA/*.tla`. Runner: `./run.sh A <module>` (patched) or `./run.sh B <module>` (base
342a7440, `run-main`); SANY: `OPT="--parser sany" ./run.sh A <module>`; `./cmp.sh <module>` compares base and patched.

## BLOCKER 1 — A4: Zenon and Isabelle prove FALSE from a valid lemma with a nested NEW VARIABLE
`V04Zenon.tla`, `V04Isa.tla` (also `V19Zenon`, `V19Isa`, `V18Isa`, `V05Isa`). Both parsers accept them and prove the result.

    LEMMA F == ASSUME NEW c, ASSUME NEW VARIABLE x PROVE x' = c PROVE FALSE
    OMITTED      \* valid: no constant c equals x' for every variable x
    THEOREM FALSE
    BY F, Zenon      \* or Isa

Generated Zenon hypothesis (constant names shortened):
`\A c : (\A x, x' : x#prime = c) => FALSE`, where `x#prime` is a FREE symbol, not the bound `x'`. Instantiating c with `x#prime`
gives FALSE. The report (sec. 6) calls the unbound primed variable "sound (an instance of the universally quantified
pair)". That holds only at negative polarity. In an assumption of a fact the instance strengthens the fact: the same
polarity error as A3. SMT binds both variables (`elim_flex`) and does not prove it.
Fix: bind the primed occurrence, by running the `elim_flex` transformation before the Zenon and Isabelle printers, or
coalesce a nested sequent whose own Flex occurs primed. The first also repairs the regression below.

## BLOCKER 2 — A1: WF/SF are not coalesced in the first-order path; Isabelle substitutes flexible variables in them
`X5.tla`, `E1Isa.tla` (6 of 6 false statements proved), `N1.tla`. Both parsers.

    VARIABLES x, z
    THEOREM Bad == x = 1 => (WF_z(z' = x) => WF_z(z' = 1))
    BY Isa          \* proved

Countermodel: x = 1,2,2,...; z = 0,2,2,... WF_z(z' = x) holds (once z = x = 2 the action <<z' = x>>_z is disabled);
WF_z(z' = 1) fails (enabled forever, never taken). `x = y, WF_x(z' = 1) |- WF_y(z' = 1)` is proved as well: this is the
acceptance criterion "x = y, [](x = 1) |- [](y = 1) must fail for each backend", with WF in place of [].
Cause: `coalesce_modal_visitor#expr` has no case for `Fair` (nor `Sub`, `Tsub`, `Internal Actplus`), so it recurses, and
isabelle.ml prints `wf(z, z#prime = x)` as an ordinary first-order function. Zenon and SMT do not prove it (Zenon raises Unsupported).
Fix: treat `Fair` like `Tquant` (`self#coalesce cx e`), and do the same for any `Sub`/`Tsub`/`Actplus` that remains. I did not
find a false proof through the last three.

## BLOCKER 3 — A3: PTL instantiates NEW VARIABLE x by an outer x on which a declared STATE/ACTION operator may depend
`V01.tla`, `V03.tla` (ACTION), `V14.tla` (under [], and `P(_)`), `V15.tla`. tlapm parser only: SANY rejects the shadowing, as
it does for the implementer's own `nested_sequent_instance_enabled_ptl_stest`.

    VARIABLE x
    THEOREM T == ASSUME NEW STATE P, ASSUME NEW VARIABLE x PROVE ENABLED (x' # P') PROVE ENABLED (x' # P')
    BY PTL          \* proved

False for P = x (the module's x): the assumption holds, because the new x is independent of P; the goal is ENABLED (x' # x').
Cause: `Coalesce.may_refer_to` handles `Defn` but answers false for `Fresh` of kind State/Action/Temporal/Unknown, which may
depend on the target just like a hidden definition. This is the hole the implementer reports as found and fixed.
Fix: return true for a non-constant `Fresh` when the declaration being instantiated is a `Flex`.
A more precise test (declared operator declared before the target) is possible.

## MAJOR — undocumented completeness regression with Zenon and Isabelle
`K3Zenon.tla`, `K3Isa.tla`: `LEMMA L == ASSUME NEW VARIABLE v, P(v') PROVE Q(v')` used under the same name,
`ASSUME NEW VARIABLE v, P(v') PROVE Q(v') BY L, Zenon` (or Isa): proved by base, fails now. Cause: `unique_hyp_name` gives the lemma's v
another name, and the free `v#prime` that used to match no longer does. Report sec. 4 does not list it, and sec. 6 calls the limitation
pre-existing. SMT still proves it. Binding x' (BLOCKER 1) should repair it.

## MINOR
1. SMT still raises `Option.No_value` in `elim_flex` for a primed declared STATE: `ASSUME NEW STATE P, P' = 1 PROVE P' = 1 BY SMT` (`X1.tla`,
   `X2.tla`). Same on base; sound (the obligation fails) but it is one of the name-keyed lookups A4 asked to make robust.
2. Fingerprints: without the magic-number bump the fix has no effect on existing caches. The integration branch must include it.
3. The report's claims for A1 ("both front-ends"), A3 (hole "found and fixed") and A4 (nested primed variable "sound") need correcting.

## What held
* Read: `add_expr` serialisation (de Bruijn depth, bounds, length-prefixed strings), holes/arguments, `deps`/`binder` cut-off, unique names,
  polarity bookkeeping in pltl.ml. I found no collision or index error.
* More than 100 further obligations on zenon/smt/isa/ls4 did not give another false proof: binder swaps, multi-bound domains, tuple binders,
  LET, records, EXCEPT, CHOOSE, \EE / \AA with one and two variables, declared STATE/ACTION/TEMPORAL operators with arguments, nested sequents at depth 2
  and 3, repeated names, constants instantiated by constants, [] / <> / ~> / ENABLED / \cdot / UNCHANGED under flexible equality.
* Completeness: SimpleEventually, SimpleMutex, Peterson, EWD840, Allocator, Euclid give the same proved and failed counts as base
  (8, 20, 24, 82 + 6 failed, 38, 13). Several valid statements are newly proved (C1*.tla: tuple binders, \EE with a constant witness).
* Not checked: the PR 354 corpus figures, the probe corpus figures, the soundness suite under the SANY parser.

## Suites
* soundness, re-run: 174 run, 174 pass (exit 0), 2 with `known:`. Matches the report.
  (The provided baseline log has 118 tests, from an older tree; I did not re-run the soundness suite on base.)
* fast, re-run: 176 run, 176 success, 0 failure. Matches the report (170 on the provided baseline + 6 new).
