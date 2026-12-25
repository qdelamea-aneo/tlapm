# Red team, round 2, lens 2 — the module system against the rules and the level discipline

Audited tree: `/home/user/wt/audit2` (commit 7251840d), binary `/home/user/ee-work/run-audit2/tlapm`.
Scratch: `/home/user/ee-work/redteam2/modules-instance/` (modules, `run.sh`, `verify.sh`, `gen_ren.py`, `upstream-lib/TLAPS.tla`).
Tags: [RUN] observed with the audit2 binary; [READ] from the source; [ARG] hand argument.
Command used everywhere: `cd /home/user/ee-work/redteam2/modules-instance && /home/user/ee-work/run-audit2/tlapm --cleanfp --toolbox 0 0 [--parser sany] <File>.tla`.
`./verify.sh` re-runs the nine modules of the findings with both binaries and both parsers; its output is in section 1.6.

## 0. Result in one paragraph

Five false theorems that mention no instance are proved with input that SANY accepts: `z' = 1` (C01),
`y' = 0 => z = 1` (C03), `z = 1` (C04), `x # 0` (H02), `y # 0` (H01), and so are the two false equivalences of H03.
Unmodified upstream proves all of them except H01, which only this branch proves. None needs a rule for `\EE`; all go through the representation of `ENABLED` and `\cdot` of an
instantiated module (`src/expr/e_action.ml`), by two independent errors: an operator parameter that reaches the scope
of `ENABLED` / `\cdot` hidden in the argument of an unexpanded operator (F1), and an already rewritten `ENABLED` that
stands under a prime inside another `ENABLED`, or in the second argument of `\cdot` (F2). Three more false theorems
need the default parser (F3: the check `primed_parametric_constant` of fix1b is incomplete; F4: a label inside an
instantiated `ENABLED`). The checks that the branch added on the module path held: `is_constant_module`,
`check_substitution_levels`, `is_leibniz`, the time of cited instance facts, `localize` / `localize_axioms` through two
levels, names of repeated declarations and definitions, capture of the names of LAMBDA parameters, submodules.
One methodological point changes how earlier "not proved by upstream" results must be read (D1): the standard library
of `run-main` is the branch's library.

## 1. Findings

### F1 — SOUNDNESS (SANY accepts; UPSTREAM) — a parameter of an instantiated operator under `ENABLED` / `\cdot`, hidden in an argument

Three instances, same cause.

| Module | False theorem | Counter-model | default | `--parser sany` | upstream (default / sany) |
|---|---|---|---|---|---|
| `C01.tla` + `C01M.tla` | `Bad == z' = 1` | `z = 0, 0, ...` | All 5 obligations proved | All 5 obligations proved | proved / proved |
| `C03.tla` + `C03M.tla` | `Bad == y' = 0 => z = 1` | `y = 0, 0, ...`, `z = 0, 0, ...` | All 5 obligations proved | All 5 obligations proved | proved / proved |
| `C04.tla` + `C04M.tla` | `Bad == z = 1` | `z = 0, 0, ...` | All 5 obligations proved | All 5 obligations proved | proved / proved |

All [RUN], re-run twice. Upstream was run with its own `TLAPS.tla` (see D1).

C04, the one with state-level arguments only:

    ---- MODULE C04M ----                          ---- MODULE C04 ----
    EXTENDS TLAPS                                  EXTENDS TLAPS
    VARIABLES x, w                                 VARIABLES y, z
    S(u) == u                                      I == INSTANCE C04M WITH x <- y, w <- z
    D(p) == ENABLED (x' = 0 /\ S(p)' = 1)          THEOREM L1 == I!D(z) <=> (z = 1)
    THEOREM TM == D(w)                             BY ExpandENABLED DEF I!D, I!S
    BY ExpandENABLED DEF D, S                      THEOREM Bad == z = 1
    ====                                           BY L1, I!TM

- `C04M` is completely proved (2 obligations, both parsers) and `TM` is valid: `D(w)` is `ENABLED (x' = 0 /\ w' = 1)`,
  which is TRUE in every state. No OMITTED lemma, no AXIOM.
- The imported fact `I!TM` is `I!D(z)`. The step that is wrong is `L1`: the instance gives
  `I!D(p) == ?$EnabledWrapper(LAMBDA x_1 : x_1 = 0 /\ I!S(p) = 1)` [RUN, printed in obligations], where the prime on
  `S(p)` is gone and `p` is free in the body. `ExpandENABLED` then yields `\E x_1 : x_1 = 0 /\ z = 1`.
- C01 is the same with `D(p) == ENABLED (x' = 0 /\ S(p) = 1)` applied to the action-level argument `z'`
  (SANY accepts `I!D(z')`): the body keeps a free `z'`, which `ENABLED` must bind; tlapm proves `I!D(z') <=> (z' = 1)`.
- C03 is the same in the second argument of `\cdot`, with a state-level argument:
  `D(p) == (x' = 0) \cdot (x' = x /\ S(p) = 1)`. `TM == D(w) <=> (x' = 0)` is valid (the intermediate state can have
  `w = 1`); tlapm proves `I!D(z) <=> (y' = 0 /\ z = 1)`, with `z` read in the current state.

Cause [READ]. `src/expr/e_action.ml`, `auto_expansion_of_defs#expr`, case `Apply ({core = Ix n}, _) | Ix n` (line 334):
inside the scope of `ENABLED` / `\cdot` an application whose level is below the bound is returned unchanged
(`else begin e end`, lines 419–422) and its arguments are not visited. The refusal for an operator parameter
(`assert (kind <> Unknown)`, line 370) is reached only when the parameter is met directly. `S(p)` has level 0 because
`Expr.Levels` gives level 0 to a parameter (`e_levels.ml`, `hyp`, `Unknown -> 0`, line 1041), so `S` is not expanded
even under a prime. Then `lambdify_action_operators#expr` drops the prime (`omit prime`, line 1065) and
`flex_to_fresh_opaque` leaves the parameter as it is (it is not a `Flex`). Controls [RUN, deleted probe C02]: the same
definitions with `p` written directly, in a `LET`, or as the argument of a declared constant operator stop with
"Declared operator `p` has unknown level and occurs within the scope of ENABLED or \cdot".
Further consequence [READ]: `Expr.SubstOp` (`compute_substitutivity_array`) has no case for the internal wrappers, so
`I!D` is taken to be substitutive in `p`, while `D` itself is not (`ENABLED` clears the flag).

Suggested fix. In `auto_expansion_of_defs#expr`, visit the arguments of an application that is not expanded (so that
the existing error is raised), or compute the level there with parameters at their worst level. More liberal: accept
the definition, record that the parameter occurs inside a wrapper, and reject an application whose argument is not a
constant. Add a case for the wrappers in `compute_substitutivity_array`.

### F2 — SOUNDNESS (SANY accepts; UPSTREAM) — an already rewritten `ENABLED` under a prime inside `ENABLED`, or in the second argument of `\cdot`

| Module | False theorem | Counter-model | default | `--parser sany` | upstream (default / sany) |
|---|---|---|---|---|---|
| `H02.tla` + `H02A.tla` | `Bad == x # 0` | `x = 0, 0, ...` | All 18 obligations proved | All 18 obligations proved | proved / proved |
| `H03.tla` + `H02A.tla` | `K3 == ENABLED ((I0!En)') <=> (x = 0)` | a state with `x = 1` | All 7 obligations proved | All 7 obligations proved | proved / proved |
| `H03.tla` | `K5 == ((x' = 0) \cdot (I0!En /\ x' = x)) <=> (x' = 0 /\ x = 0)` | `x = 1`, `x' = 0` | (same run) | (same run) | proved / proved |
| `H01.tla` + `H01B.tla` + `H02A.tla` | `Bad == y # 0` | `y = 0, 0, ...` | All 5 obligations proved | All 5 obligations proved | 1/5 failed / 1/5 failed |

All [RUN], re-run twice.

    ---- MODULE H02A ----                 ---- MODULE H02 ----  (extract)
    VARIABLE x                            I0 == INSTANCE H02A
    En == ENABLED (x' # x /\ x = 0)       F == ENABLED ((I0!En)' /\ x' = 1)
    ====                                  THEOREM L1 == F <=> (x = 0)     BY ExpandENABLED DEF F, I0!En
                                          THEOREM L2 == I0!En <=> (x = 0) BY ExpandENABLED DEF I0!En
                                          THEOREM L3 == ~F                \* by L2, PTL, ENABLEDrules, ExpandENABLED
                                          THEOREM Bad == x # 0            BY L1, L3

- `I0!En` is equivalent to `x = 0` (L2, valid). `F` is `ENABLED (x' = 0 /\ x' = 1)`, that is FALSE; L3 proves it
  correctly without expanding under the prime. L1 is the wrong step: its obligation is
  `(\E x_2 : (\E x_1 : x_1 # x /\ x = 0) /\ x_2 = 1) <=> x = 0` [RUN]: the prime on `I0!En` is gone and the `x`
  inside it is not the bound `x_2`.
- H01 is the same error made when a module is instantiated: `H01B` defines `F` and proves `~F` (13 obligations, all
  proved, both parsers); `I1 == INSTANCE H01B WITH x <- y` gives `I1!F` the same wrong form, and `y # 0` follows from
  `I1!TB`. Upstream fails here only because `ExpandENABLED` did nothing at two levels of INSTANCE before fix2: the
  fix made this false theorem provable.
- `K4 == ENABLED ((I0!En)')` is valid and cannot be proved (obligation `\E r_0 : \E x_1 : x_1 # x /\ x = 0`) [RUN, deleted probe].

Cause [READ]. `src/expr/e_action.ml`, `lambdify_action_operators#expr`, lines 1025–1030:

    | Apply ({core=Internal (ENABLED | Cdot)}, [{core=Lambda _}]) -> e
    | Apply ({core=Opaque s}, [{core=Lambda _}]) when (s = enabled_op_name) || (s = cdot_op_name) -> e

The wrapper is returned unchanged whatever the scope `(a, b)`. When it stands under a prime within `ENABLED` (or
unprimed in the second argument of `\cdot`) the free variables of its body must be replaced by the bound ones; the
`Prime` case then removes the prime (line 1065). `auto_expansion_of_defs#expr` has the same shortcut (lines 214–219,
with the comment "Assume that ... all occurrences in its scope have been lambdified"), so definitions inside the
wrapper are not expanded either. The 40 forms of the differential battery `Ren.tla` (section 2.3), which have no
wrapper inside the scope, are all rewritten consistently.

Suggested fix. Return the wrapper unchanged only when `(a, b) = (None, None)`. Inside a scope, traverse the body of
the LAMBDA with that scope (its parameters are constants), or refuse with an error when the body has a free variable.

### F3 — SOUNDNESS (default parser only; SANY rejects; UPSTREAM) — `primed_parametric_constant` misses primes that are not written on the constant

| Module | Proved | Reading by substitution | Result |
|---|---|---|---|
| `B02.tla` + `B02M.tla` | `T1 == ~J(y)!D`, `D == ENABLED (P(c) # c)`, `P(z) == z'` | `ENABLED (y' # y)`, TRUE | All 6 obligations proved, with `T3 == ENABLED (y' # y)` in the same module |
| `B02.tla` | `T2 == ~J(y)!D2`, `D2 == ENABLED Q(LAMBDA u : u' # u)`, `Q(Op(_)) == Op(c)` | the same | (same run) |
| `B01.tla` + `B01M.tla` | `T1 == ~J(y)!D`, `D == (x' # x) \cdot (x = c /\ x' = x)` | `y' # y`; false for `y = 0, 1, ...` | All 5 obligations proved |
| `B01.tla` | `T2 == ~J(y)!E`, `E == ENABLED D` | TRUE | (same run) |

with `J(a) == INSTANCE ...M WITH c <- a, x <- y`. [RUN, twice.] SANY: "Level error in applying operator J!D: The level
of argument 1 exceeds the maximum level allowed by the operator". Upstream proves both modules.
This is the case that fix1b reports as closed ("Only the ENABLED/\cdot case is closed"; its I02).

Cause [READ]. `src/module/m_elab.ml`, `primed_parametric_constant` (line 683): the visitor follows a definition
referenced by a bare `Ix`, but for `Apply (Ix P, [c])` the arguments are visited with the scope of the application, not
with the scope that the body of `P` gives to its parameter; an argument that is a LAMBDA is treated likewise; and both
arguments of `\cdot` get the scope `Unprimed`, although an unprimed constant in the second argument is evaluated in
the intermediate state. Control `B03.tla`: with the prime written on `c` the instance is refused.
Suggested fix: visit the arguments of every application of a defined or second-order operator, and the whole second
argument of `\cdot`, with the scope `Primed`; or check the level of the arguments where a parametrised instance is applied.

### F4 — SOUNDNESS (default parser only; UPSTREAM) — a label inside an instantiated `ENABLED`

`Z02.tla` + `Z01M.tla`: `Lb == ENABLED (lab :: (x' # x /\ x = 0))` in the instantiated module;
`THEOREM W1 == ~ I!Lb!lab` with `OBVIOUS`: `All 1 obligation proved` [RUN, twice]. `I!Lb!lab` is the action
`y' # y /\ y = 0`; `W1` is false for `y = 0, 1, ...`. With `--parser sany` the obligation is
`~(lab::(y' # y /\ y = 0))` and fails (1/1). Upstream proves it with the default parser.
Cause [READ]: `src/expr/e_deref.ml`, `deref_label` / `reify_cx`: the parameter of the LAMBDA of the wrapper counts as an
identifier bound around the label, and the placeholder `\A x_2` remains (`\A x_2 : x_2 # y /\ y = 0`). The label omits
nothing in the source, so this differs from the accepted case "labels that omit a rigid binder"; the mechanism is the
same. The check added by the branch runs only when a `Flex` is bound around the label.
`I!En!1` (positional selector) gives the bare `LAMBDA x_1 : x_1 # y` as a formula; no backend proved anything with it.
Suggested fix: refuse a subexpression name that crosses the LAMBDA of an internal wrapper.

### D1 — DOC / method — the library of `run-main` is the branch's library

`/home/user/ee-work/run-main/lib/tlapm/stdlib` is a link to `/home/user/tlapm/library`, whose `TLAPS.tla` is identical
to the branch's (no definition of `EnabledWrapper`). With it, the upstream binary fails on every `ExpandENABLED` of an
instantiated definition with `Operator "EnabledWrapper" not found`, also on upstream's own
`ENABLED_INSTANCE_nullary_op_test` [RUN]. With upstream's `TLAPS.tla` in the module directory (`upstream-lib/`,
from `git show 342a7440:library/TLAPS.tla`) upstream proves C01, C03, C04, H02, H03. Any earlier
"upstream does not prove it" on a module that expands an instantiated `ENABLED` or `\cdot` should be re-run this way.

### D2 — DOC — fix1b-report

"Only the ENABLED/\cdot case is closed" is not true (F3). Its soundness paragraph for legal instances ("variables stay
state functions") omits the condition that F1 and F2 violate: the instantiated form of `ENABLED` must be right.

### Completeness

- Valid and not provable: `ENABLED ((I0!En)')` (F2).
- An operator parameter written directly under `ENABLED` in a module makes every INSTANCE of it fail, also when all
  applications have constant arguments (pre-existing); the hidden form of F1 is accepted.
- Default parser: after proving a module with a submodule that refers to a declaration of the enclosing module, tlapm
  processes the submodule alone and aborts with `Operator "c" not found` (probe deleted; same with upstream).

### 1.6 Output of `./verify.sh` [RUN, last run; the 36 lines of the script are summarized, one line per module]

    C01   audit2/default : [INFO]: All 5 obligations proved.     upstream/default: All 5 proved   (sany: same for both)
    C03   audit2/default : [INFO]: All 5 obligations proved.     upstream/default: All 5 proved   (sany: same for both)
    C04   audit2/default : [INFO]: All 5 obligations proved.     upstream/default: All 5 proved   (sany: same for both)
    H01   audit2/default : [INFO]: All 5 obligations proved.     upstream/default: 1/5 failed     (sany: same for both)
    H02   audit2/default : [INFO]: All 18 obligations proved.    upstream/default: All 18 proved  (sany: same for both)
    H03   audit2/default : [INFO]: All 7 obligations proved.     upstream/default: All 7 proved   (sany: same for both)
    B01   audit2/default : [INFO]: All 5 obligations proved.     upstream/default: All 5 proved   (sany: rejected by SANY)
    B02   audit2/default : [INFO]: All 6 obligations proved.     upstream/default: All 6 proved   (sany: rejected by SANY)
    Z02   audit2/default : [INFO]: All 1 obligation proved.      upstream/default: All 1 proved   (sany: 1/1 failed, both)

## 2. What held

### 2.1 Constant modules and the levels of substitutions (ideas 1, 3)

- `A01.tla`: a module without VARIABLE whose theorem is `ASSUME NEW VARIABLE x PROVE ...` (EEProphecy, `CONSTANT Pi`),
  instantiated with `Pi <- {y}`: refused by `check_substitution_levels` and by SANY. [RUN]
- [READ] `is_constant_module`: `Expr.Levels` gives 1 to a `NEW VARIABLE` hypothesis, 2 to a prime, `[A]_v`, `\cdot`,
  3 to every temporal operator and to `\EE` / `\AA` whatever the body, 1 / 2 to the internal wrappers; an operator
  has the level of its body with constant parameters. I found no formula of level 0 that a state-level value of a
  constant can falsify. Units that are not inspected (ASSUME, submodules, USE / HIDE) are level 0 or not imported.
- Level of the substituted expression [RUN, `B04.tla` and its variants listed in its header]: a variable, a variable
  bound by `\EE`, a `NEW STATE` parameter, a state-level definition are refused for a CONSTANT of a non-constant
  module, and an ACTION parameter for a VARIABLE; a bound constant and a `NEW CONSTANT` are accepted. Only operator
  and instance parameters (`Unknown`, level 0) pass unchecked, which is F3 and the "open" item of fix1b.
- Theorems of a parametrised instance cannot be used: `D01.tla`, 17 ways to cite `I(y)!T` or `I!T` for the valid
  `T == c' = c` (applied, unapplied, with DEF, USE, each backend, through a step): 17 failures. [RUN]
  Caution for anyone repeating it: a support obligation is "trivial" when ANY fact of the context, hidden or not, is
  the same expression (`prep.ml`, `find_fact`, time flag ignored), so several false theorems with the same statement in
  one module mask each other. [READ] This relies on the invariant "a Now fact in the context implies a Now scope".
- With SANY, the application sites are checked by SANY; I found nothing that SANY accepts there apart from F1 and F2.

### 2.2 Facts of instances: assumptions, time, positions (idea 4)

- `T01.tla` (default parser): a constant module with `ASSUME A == c = 0`, instantiated with the state function `y`
  (legal). Nine false theorems that use `I!A` / `I!T` to get `y = 0` or `[](y = 0)` (BY, USE, step, PTL, DEF):
  9 failures, one each. With SANY, `BY I!A` aborts with `Conversion_failure` (known).
- `V01.tla`: EEElim with a lemma of an instance that holds only under the instantiated assumption `1 = 0`: four
  attempts, all refused or failing at the support obligation, both parsers.
- `L01.tla` (+ `L01M`, `L01Mid`): named and unnamed assumptions, definitions, theorems, module-level USE, a theorem
  with `NEW VARIABLE`, through two levels of INSTANCE: every imported statement has the right hypotheses in the right
  order and refers to the right definitions. `L02.tla`: `LET` and `DEFINE` instances, positive and negative. [RUN]
- `Q01.tla`: theorems with `NEW VARIABLE h` and `\EE g` instantiated with `x <- h, w <- g` (clash of names): the
  de Bruijn structure is right; only the printed names are confusing (`h_1` / `h_1_1`).

### 2.3 The internal form of ENABLED and \cdot (ideas 2, 5), apart from F1 and F2

- `Ren.tla` / `RenM.tla` (`gen_ren.py`): 40 forms (definitions of each level, primed definitions, operators with
  arguments, second-order operators, UNCHANGED, `[A]_v`, `<<A>>_v`, LET, CHOOSE, quantifiers, IF, CASE, EXCEPT,
  nested and primed ENABLED, `\cdot` in both positions) instantiated by a pure renaming and compared with the
  direct formula: `All 120 obligations proved`.
- `G01.tla`, `G02.tla`: the LAMBDA parameter `x_1` against a variable `x_1` of the instantiating module, declared
  before or after the instance and reaching the body through an instance parameter: 11 backends / methods, no capture.
- `R01.tla`: ENABLEDaxioms / ENABLEDrewrites on `ENABLED (x' = 1 /\ P')` with `P` hidden, instantiated, or expanded:
  12 false equivalences, none proved.
- Reserved names: nothing new beyond fix2; a LOCAL definition gets `P$1`, which no backend confuses with `P`, `P_1`,
  `P1`, `P__1`, ... (`K01`–`K03`, 64 + 10 false theorems, both parsers).

### 2.4 EXTENDS, repeated names, submodules (ideas 6, 7)

- `X01.tla`: `VARIABLE x` declared by two extended modules (SANY accepts it in this build): tlapm treats them as two
  variables everywhere (`DA = DB` fails, `ENABLED (DA' = 1 /\ DB' = 2)` is proved); no contradiction, `FALSE` not proved.
- `N01.tla`: two unnamed instances that define `D` differently: the hidden definitions are `D` and `D_1` in the
  obligations; 5 false theorems fail, both parsers.
- Submodules [RUN, probes deleted except `S01.tla`]: the proof of a theorem of a submodule is an obligation of the
  enclosing module with both parsers (`S01`: 1/3 failed); a submodule is not visible from a module that does not
  contain it; the instance of a submodule goes through the same level check.

## 3. Not covered

- The rules themselves on formulas that contain the wrong forms of F1 / F2. The checker gives level 1 to a wrapper
  without prime; in both findings the true meaning is still a state predicate, so I expect no wrong verdict of a
  rule, but I did not test it.
- WF / SF with a hidden parameter (same cause as F1; one probe showed the wrong form
  `<>[](\E x_2 : x_2 = z' /\ ~x_2 = y)`, no false theorem was built).
- Fingerprints across a change of the instantiated module; `--parser sany` with LET INSTANCE (not implemented).
- A parameter substituted for a VARIABLE and applied to an action (`I(y')!D`): ill-formed, no meaning to contradict.
- RECURSIVE operators, `-+->`, operators as instance arguments, TLC modules.
- Whether SANY's own notion of constant module and of Leibniz operator differs from tlapm's in a case where both accept.

## 4. Files

| Files | Role |
|---|---|
| `C01`, `C03`, `C04` (+ `...M`) | F1 |
| `H02`, `H03` (+ `H02A`), `H01` (+ `H01B`) | F2 |
| `B01`, `B02` (+ `...M`), `B03`, `B04` (+ `B03M`, controls) | F3 |
| `Z02` (+ `Z01M`) | F4 |
| `T01`, `D01`, `G02` (+ `G01`, `G01M`), `R01`, `X01` (+ `X01A`, `X01B`) | the five most instructive failed attacks |
| `A01`, `V01`, `L01`, `L02`, `N01`, `Q01`, `K01`–`K03`, `S01`, `Ren`, `RenM`, `gen_ren.py` | other attacks that held |
| `run.sh`, `verify.sh`, `upstream-lib/TLAPS.tla` | runners; upstream's library (D1) |
