# Red team, round 3 — ENABLED and \cdot of instantiated modules

Audited tree `/home/user/wt/audit3` (13e7795b), binary `/home/user/ee-work/run-audit3/tlapm`. Modules and runners: `/home/user/ee-work/redteam3/enabled-forms/`.
Tags: [RUN] observed; [READ] from the source; [ARG] hand argument.
Command: `tlapm --cleanfp --toolbox 0 0 [--parser sany] File.tla`; `./run.sh audit3|audit2|main File [tlapm|sany]` prints one line per module, `./verify.sh` re-runs all modules of the findings (`verify.out` is its output, 56 lines). Every "all proved" below was observed at least twice, except W3 (once per parser).

## 0. Result

Verdict: REJECT. Four independent causes let false theorems be proved. All modules below are accepted by SANY, are completely proved with both parsers, and contain no OMITTED, AXIOM or ASSUME.

| | Smallest false theorem | Cause | Upstream |
|---|---|---|---|
| R1 | `FALSE` (`W1`, `W2`, `W3`) | NEW in this branch. A definition is expanded because of its argument after WF/SF have been rewritten, so the WF/SF in its body is instantiated literally | module refused (abort) |
| R2 | `z' = 1` (`S6`, `S3`) | NEW reach in this branch, family of N4. A LAMBDA parameter in a form counts as a constant for the back-ends | module refused; the same defect without INSTANCE (`S1`: `y' = y`, `S4`) is proved |
| R3 | `z' # 5` (`P3`; with an instance: `P4`) | the action front-end distributes a prime over the arguments of any hidden operator | `P3` proved; `P4` refused |
| R4 | `y = z` (`Q6`, `Q5`) | the second anonymization in `lambdify` shifts the free variables of every `LET q == [i \in S |-> e]` | proved |

R1 is the important one for this lens: it comes from condition C-expand, it needs only a helper such as `Live(A) == WF_x(A)`, and the former tool refused such modules.
The core translation (nested ENABLED, `\cdot`, primes, hidden arguments, three and four levels of modules) held against an evaluator of Specifying Systems 17.8 that does not use tlapm: 721 of 722 generated equivalences proved, the last one inconclusive (section 2.1).

## 1. Findings

### R1 — SOUNDNESS (regression) — WF / SF in a definition that is expanded because of its argument

    ---- MODULE W1M ----                              ---- MODULE W1 ----
    EXTENDS TLAPS                                     EXTENDS TLAPS
    VARIABLE x                                        VARIABLE y
    Live(A) == WF_x(A)                                I == INSTANCE W1M WITH x <- y \ y
    D == Live(x' # x)                                 THEOREM L1 == ~ENABLED <<(y \ y)' # y \ y>>_(y \ y) BY ExpandENABLED
    THEOREM TM == D => []<><<x' # x>>_x               THEOREM L2 == I!D BY L1, PTL DEF I!D
      <1>1. ENABLED <<x' # x>>_x BY ExpandENABLED     THEOREM L3 == ~<<(y \ y)' # y \ y>>_(y \ y) OBVIOUS
      <1>q. QED BY <1>1, PTL DEF D, Live              THEOREM Bad == FALSE BY L2, I!TM, L3, PTL
    ====                                              ====

[RUN] `W1M`: `All 5 obligations proved`; `W1`: `All 11 obligations proved`; both parsers. audit2 and upstream: exit code 3 at the INSTANCE.
Variants, same result: `W3` (`x <- 0`, no variable at all) and `W2` + `W2M` (`Live(v) == SF_v(v' # v)`, `D == Live(x)`: SF, and an argument that is only state-level).

False step: `L2`. `TM` is valid. In `I!D` the ENABLED must bind a fresh `x$`: `\E x$ : x$ # {}` is TRUE in every state, while `<<{}' # {}>>_{}` never holds, so `I!D` is FALSE on every behavior (e.g. `y = 0, 0, ...`). `L1` and `L3` are valid.
The obligation shows the wrong form [RUN, first version of `W1` with `x' = x + 1` and `x <- y * 0`]: `PROVE WF_(y * 0) ((y * 0)' = y * 0 + 1)`, i.e. the unrewritten fairness formula with the substitution applied inside it.

Cause [READ].
- `Expr.Action.lambdify` (`src/expr/e_action.ml:3091`) replaces WF/SF by their definition with ENABLED ONCE, in the unit as it is written, before `expand_definitions`.
- `auto_expansion_of_defs#expr` then expands `Live(x' # x)`: `position_visitor` puts the action of a `Fair` at `Cur` and its subscript at `Bnd`, so `arguments_need_expansion` answers true. The result of `expand ()` (`e_action.ml:992`) is `WF_x(x' # x)`, from the ORIGINAL body.
- Neither `auto_expansion_of_defs` nor `lambdify_action_operators` has a case for `Fair`; no variable is replaced in it.
- The change of `m_elab.ml` (`lambdify_enabled_cdot` keeps the original units in the context) and the new argument rule make this reachable. Before, the parameter `A` under ENABLED stopped the instance.

This contradicts "C-expand ... expanded, and to its ORIGINAL body" of the author's report, section 2.2: the original body still contains WF/SF. The same path serves the statements of theorems (`lambdify_sequent`) [READ, not run].
Fix: apply `E_tla_norm.expand_fairness` to the result of `expand ()` when `_instantiation` (or to all bodies kept in the context), and make a `Fair` that reaches `lambdify_action_operators` with `_instantiation` a failure.

### R2 — SOUNDNESS — a LAMBDA parameter under ENABLED (or a prime) is treated as a constant

    ---- MODULE S2M ----                       ---- MODULE S6 ----
    VARIABLE x                                 EXTENDS TLAPS
    D(p) == ENABLED (x' = 0 /\ p = 1)          VARIABLES y, z
    ====                                       I == INSTANCE S2M WITH x <- y
                                               Op(F(_)) == F(z')
                                               THEOREM L == \A c : I!D(c) = (c = 1) BY ExpandENABLED DEF I!D
                                               THEOREM T == Op(I!D) = Op(LAMBDA a : a = 1) BY L DEF I!D
                                               THEOREM E == Op(I!D) BY ExpandENABLED DEF Op, I!D
                                               THEOREM Bad == z' = 1 BY T, E DEF Op
                                               ====

[RUN] `All 9 obligations proved`, both parsers; `T` by Isabelle.
Counter-model of `Bad`: `z = 0, 0, ...`. `L` is valid because `c` is a constant. `Op(I!D)` is `\E x$ : ENABLED (x$ = 0 /\ z' = 1)`, TRUE; `Op(LAMBDA a : a = 1)` is `z' = 1`. So `T` is false.
This is the theorem of N4. The author closed the path through `ExpandENABLED` (`check_wrapper_parameters`); the path through a back-end is open.

Two more places with the same cause:
- `S3`: `I!D` hidden, `T == Op(LAMBDA a : I!D(a)) = Op(LAMBDA a : a = 1) BY L`. [RUN] All 9 proved, both parsers.
- No INSTANCE, no ENABLED, `S1`. [RUN] `All 5 obligations proved`, both parsers, audit3 AND upstream:

      G(u) == u'          Op(F(_)) == F(y)
      THEOREM L == \A c : G(c) = c BY DEF G
      THEOREM T == Op(LAMBDA a : G(a)) = Op(LAMBDA a : a) BY L
      THEOREM Bad == y' = y BY T DEF Op, G          \* false for y = 0, 1, ...

  `S4` is `S6` without INSTANCE (`D(p) == ENABLED (y' = 0 /\ p = 1)`): all 9 proved, audit3 and upstream.

Cause [READ]. A parameter of a LAMBDA has kind `Unknown` and level 0. Isabelle rewrites under the LAMBDA with `\A c : ...`, which holds for constants only.
- `wrapper_clean` (`e_action.ml:593`) looks at the level only, so the form with the free parameter `a` is "clean" and stays a form. This violates the author's own C-read ("the free identifiers of `B` cannot be given nonconstant values afterwards"). `has_free_unknown` exists and is used only for primes.
- `coalesce_modal_visitor#apply` (`src/frontend/coalesce.ml:612`): an application is not coalesced if its arguments have level 0; `a` has level 0, so `G(a)`, `I!D(a)` stay although the operator is not substitutive in this position.

Fix: in `coalesce.ml`, an argument with a free `Unknown` identifier at a non-substitutive position must raise `Cannot_coalesce` (as `LAMBDA a : a'` does already), also for the applied wrapper. In `normalize_wrappers`, a form with a free `Unknown` is not clean; written as `\E v : ENABLED B` it is refused by the coalescing [READ: a declared `Unknown` is an identity there, so `binder` returns None]. Only the first change closes `S1` and `S4`.
`Op(G)` without LAMBDA was not proved (`S7`, 2 attempts with Isabelle methods); the obligation has the same defect in principle.

### R3 — SOUNDNESS — `D(z)'` is read as a function of the value of `z'`

    ---- MODULE P3 ----
    EXTENDS TLAPS
    VARIABLE z
    D(p) == ENABLED (p' # p)
    THEOREM A == D(z)'
      <1>1. D(z) BY ExpandENABLED DEF D
      <1>q. QED BY <1>1, PTL
    THEOREM B == ~ D(5)'
      <1>1. ~D(5) BY ExpandENABLED DEF D
      <1>q. QED BY <1>1, PTL
    THEOREM C == z' = 5 => D(5)' BY A
    THEOREM Bad == z' # 5 BY B, C
    ====

[RUN] `All 15 obligations proved`, both parsers, audit3 and upstream. `P4` + `P4M` is the same through an instance (`D(p) == ENABLED (x' = 0 /\ p' # p)`, `I!D(z)'`): all 15 proved, both parsers, audit3; upstream refuses the instance.
Counter-model: `z = 5, 5, ...`. `A` and `B` are valid; `C` is false at the first step: `z' = 5` and `D(5)' = (ENABLED (5 # 5)) = FALSE`.
SMT, Zenon and Isabelle each prove `ASSUME z' = 5, D(z)' PROVE D(5)'` (`P1`). The unprimed `ASSUME z = 5, D(z) PROVE D(5)` fails, as it must.

Cause [RUN, SMT file; READ]. The SMT file has `Anon_h...(z') = TRUE` and the goal `z' = 5 => Anon_h...(5) = TRUE`. `process_eob` runs `symbol_commute` before `coalesce_modal`, and `prime_commuter` (`src/frontend/action.ml:135`) has no case for `Apply ({core = Ix n}, args)` of a definition: line 171 `| _ -> super#expr scx e` turns `D(z)'` into `D'(z')`. The coalescing then sees the operator `D'` (not an `Ix`) and keeps `z'` as an ordinary argument, so the substitutivity information, which is right for `D`, is never consulted. The comment at the head of the file admits it ("we treat all of them as leibniz").
Consequence for this branch: the claim "a hidden `I!D(z')` is coalesced as a whole, like `D(z')`" does not extend to `I!D(z)'`.
Fix: in `prime_commuter`, distribute over a defined (or declared nonconstant) operator only if all arguments are constant or at a substitutive position; otherwise keep the prime and let the coalescing name the whole application.

### R4 — SOUNDNESS — a function in a LET of an instantiated module refers to the wrong variable

    ---- MODULE Q6M ----                              ---- MODULE Q6 ----
    EXTENDS TLAPS                                     EXTENDS TLAPS
    VARIABLES x, w                                    VARIABLES y, z
    D == LET q == [i \in {x} |-> i] IN DOMAIN q       I == INSTANCE Q6M WITH x <- y, w <- z
    THEOREM TM == D = {x} BY DEF D                    THEOREM L == I!D = {z} BY DEF I!D
    ====                                              THEOREM Bad == y = z BY L, I!TM
                                                      ====

[RUN] `Q6M`: 1 proved; `Q6`: `All 4 obligations proved`, both parsers, audit3 and upstream. Same for `Q5`, with `LET q[i \in {x}] == i`.
Counter-model of `Bad`: `y = 0`, `z = 1`. `I!D` is `{y}`, not `{z}`.
No ENABLED, no `\cdot`, no operator is needed: the damage is done by the pass that rewrites ENABLED, which runs on every instantiated module. In `Q1` the identifier becomes the next declaration or definition, whatever it is: `[i \in {I!e} |-> i]` for `x` followed by a definition `e`.

Cause [READ]. `lambdify_action_operators#expand` calls `E_anon.anon#expr` on an expression that is already anonymized (`e_action.ml:1683`), to bind its fresh `Opaque` names. `E_anon.anon_sg#defn` (`src/expr/e_anon.ml:283`) is not idempotent: for `Operator (q, Fcn _)` it adds a declaration for a recursive `q`, visits the body, then applies `shift (-1)`. The second time the body does not count that declaration, so every free index of the function is off by one. With several levels of INSTANCE the shift is applied once per level [ARG].
The same call is made on proof obligations by ExpandENABLED, ExpandCdot and Lambdify. Visible LETs have been expanded there [RUN, `E2`]; the body of a hidden definition is visited [READ]. The two modules that try to use it (`K1`, `K2`) prove nothing false; I did not find out why, so treat it as latent.
Fix: use a subclass of `anon` whose `defn` does not touch `Fcn` for this second pass. A regression test needs a LET with a function; the author's batteries have none, and neither has mine.

### C1 — COMPLETENESS — `CONSTANT F(_)` applied to a primed variable under ENABLED

`D == ENABLED (F(x') = x)` in a module with `CONSTANT F(_)`: `INSTANCE` aborts with exit code 3, "A declared operator cannot be expanded" (`DD2` + `D2M`) [RUN; upstream too]. `ENABLED (x' = F(x))` works. The operator is constant, so `F(x_1)` would be right; `kind = Constant` could be treated like `Unknown` with `_instantiation` [ARG].
Also refused by all versions: a module with `\E <<i, j>> \in S : ...` anywhere, even without ENABLED (`X2`) [RUN].

### C2 — COMPLETENESS — ENABLEDrewrites does not terminate

`THEOREM ENABLED (x' = 1 /\ x' = 2) BY ENABLEDrewrites` (`E4`) runs without end in audit3 (killed after about two minutes) and in upstream (killed after 25 s) [RUN]. tlapm ignores SIGTERM meanwhile.

## 2. What held

### 2.1 Differential test against an independent evaluator [RUN]

`gen/gen.py` writes random modules and computes the truth of each instantiated definition with its own evaluator of 17.8, over a four-element universe, for the ten classes of `(y, z)` with respect to 0, 1 and each other. The theorem is `I!D(arg) <=> <disjunction of the classes>`, `BY ExpandENABLED, ExpandCdot, Z3T DEF ...`. A proof shows that the translation agrees with 17.8 on the shape; unlike the author's battery it does not compare tlapm with tlapm.
Shapes: nested ENABLED, `(ENABLED ...)'`, `\cdot` (nested, and with unprimed second argument), UNCHANGED, `[A]_v`, `<<A>>_v`, `\E`, LET, second-order operator with LAMBDA, hidden identity `S(u)`, helper operators that contain ENABLED, an inner instance with its own ENABLED, and arguments `0`, `y`, `z`, `y'`, `z'` (outside) or `x`, `x'`, `K`, `S(x)`, `IF ...` (inside the module). Substitutions: `y`, a constant, and two IF expressions that are not surjective.

| Battery | Modules | Theorems proved |
|---|---|---|
| inner module, module, instantiating module; default parser | 34 (seeds 1-8, 101-103, 201, 203-224) | 521 of 522 |
| the same, `--parser sany` | 3 (302-304) | 36 of 36 |
| one more level of INSTANCE (`gen3.py`) | 4 | 56 of 56 |
| parametrized instance `I(b)`, used as `I(y)!D` (`gen4.py`) | 8, and 1 with SANY | 108 of 108 |

The exception is `D14` of `G207` (truth: TRUE everywhere). Class by class, no negation is proved and 8 of 10 positive cases are; I read it as a limit of Z3, not established.
Seeds 202 (error of my generator), 225, 301 and P9 (evaluator too slow, or not run) gave nothing. On audit2, seeds 5, 6 and 201 stop at the failed assertion of the old code, so the battery could not be calibrated on the old false theorems.
Limits: the truth is computed over four values, equality logic only [ARG that this suffices for these formulas: not proved]; everything is expanded by DEF; no WF/SF, no LET function, no operator that stays hidden. R1, R2 and R4 are exactly outside these limits.

### 2.2 Hand-written attacks [RUN]

- `H1`, 20 false or unprovable theorems with hidden or visible `I!D`, `I!C` at a state or action argument, through a second operator, a LET, second-order operators, `NEW STATE`, `NEW STATE P(_)`, `NEW ACTION`, PTL, ENABLEDrewrites, ExpandENABLED: 20 failures.
- `P2`, 15 theorems: 13 false readings of `I!D(z')`, `(I!D(z))'`, LET `d(p) == I!D(p)`, `ENABLED I!D(z')`, `\cdot` with ExpandCdot alone or with ExpandENABLED, and Lambdify: 13 failures. The other two (`L` and `\A c \in {z'} : ...`) are valid and proved.
- `X1` + `X1M`: ENABLED, WF and SF written directly in 21 syntactic positions of a definition (domains, CHOOSE, set and function constructors, EXCEPT, CASE, records, `\X`, bounds, LET, `\EE`, subscripts, nested WF/SF) and in two theorem statements (domains of NEW, nested ASSUME): no raw ENABLED is left in any obligation. This is how R4 was found.
- ENABLEDaxioms with an action hidden in a LET (`E2`), and with ExpandENABLED (`E3`): refused.

### 2.3 Read, no defect found [READ]

- Shift order (N2): `compose (shift n) s` is right for binders between two LAMBDAs; forms of earlier calls take the ordinary `Lambda` case. Exercised by 2.1.
- Condition (c) of `arguments_need_expansion` covers operators passed through several second-order operators, because every application with a binding argument is expanded.
- Level of the forms: ENABLED form 1, `\cdot` form 2; the arguments' weights are kept, so a parameter read in the current state still raises the level. The collection by name is protected by `shadows`.
- PTL and coalescing keys: LAMBDA and bound identifiers are written as de Bruijn indices, definitions by their (instance-prefixed) name; I found no two different forms with one key, nor two instances identified.
- `e_eq`, `e_tquant` (`slevel_enabled_lambda`, refusal of the `\cdot` form), `e_deref`, fingerprints (LAMBDA with parameter numbers, names of the forms) are conservative with respect to the meaning.
- `collect_primed_vars` of `e_action.ml` returns None as soon as a parameter of a form occurs, so ENABLEDaxioms and ENABLEDrewrites do not split on it.

## 3. Not covered

- AutoUSE with only some definitions given (random or by hand); only read.
- The TLAPM-only case of a nonconstant argument for a constant of the module (`J(y)!D`, removal of `primed_parametric_constant`): read, not attacked by a run beyond `gen4.py`, which substitutes a parameter for a VARIABLE.
- Theorem statements with a helper such as `Live(...)` (R1 through `lambdify_sequent`).
- Recursive operators, `-+->`, LET INSTANCE, SANY conversion code (used, not read), Isabelle and Zenon printing of the forms.
- The rules for `\EE` / `\AA` applied to formulas damaged by R1 or R4.
- Fingerprints across versions of an instantiated module.

## 4. Files

`W1`, `W2`, `W3` (+ `W1M`, `W2M`): R1. `S6`, `S3`, `S4`, `S1` (+ `S2M`), `S7`: R2. `P3`, `P4` (+ `P4M`), `P1`: R3. `Q5`, `Q6` (+ `...M`), `Q1`: R4. `DD1`, `DD2`, `X2`: C1. `E4`: C2. `H1`, `P2`, `X1`, `E2`, `E3`, `K1`, `K2`: attacks that held. `gen/`: generators and their modules. `out/`: outputs.
