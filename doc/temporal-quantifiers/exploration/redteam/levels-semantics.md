# Red team, lens 2 — levels, stuttering invariance, well-formedness, semantic soundness of the accepted shapes

Audited tree: `/home/user/wt/audit` (commit 9787252b), binary `/home/user/ee-work/run-audit/tlapm`.
Scratch: `/home/user/ee-work/redteam/levels-semantics/` (modules, `run.sh`, probe generators).
Tags: [RUN] observed with the audit binary; [READ] from `src/expr/e_tquant.ml`; [ARG] hand argument.
Command used everywhere: `cd /home/user/ee-work/redteam/levels-semantics && /home/user/ee-work/run-audit/tlapm --cleanfp --toolbox 0 0 <File>.tla`.

## 0. Result in one paragraph

Two false theorems are proved, both only with tlapm's own parser and both through an INSTANCE that SANY rejects
(upstream issue #213: a CONSTANT of a non-constant module replaced by a non-constant expression). In the first one the
rule step is legitimate in the instantiated module and the false statement is imported. In the second one the RULE STEP
ITSELF is wrong: `slevel_enabled_lambda` gives level 1 to a "lambdified" ENABLED whose body still contains a prime, so an
assumption that tlapm itself proves equivalent to the action `~(y' = y)` passes CleanCtx. With legal input I found no
hole: about 215 probes of the level function, SI, WF, SafePos and of the eight checkers gave the right verdict, the two
time attacks fail at the PTL step as they must, and no backend instantiated a `NEW CONSTANT` of a rule-proved theorem by
a state function. Five natural valid uses are refused.

## 1. Findings

### F1 — SOUNDNESS (default parser only) — a rule-proved theorem with a level-0 side condition is imported through an illegal INSTANCE

- Files: `InstConstProphM.tla` (auxiliary, valid), `InstConstProph.tla`.
- Command: `tlapm --cleanfp --toolbox 0 0 InstConstProph.tla` → `[INFO]: All 9 obligations proved.` [RUN, 3 times]
- `--parser sany`: SANY rejects the module: "Level error in instantiating module 'InstConstProphM': The level of the
  expression or operator substituted for 'Pi' must be at most 0." [RUN]
- Statement proved (theorem `T`):
  `\EE p : (p \in {y}) /\ [][y' # y /\ p = y /\ p' \in {y}]_<<p, y>>`
- Counter-model: `y = 0, 1, 2, 2, 2, ...`. `p = 0` initially. A step that changes `<<p, y>>` must change `y`, with
  `p = y` before the step and `p'` equal to the OLD `y`. Step 0→1: `p = 0`, `p' = 0`. Step 1→2: `p = 0 # 1 = y`.
  Steps that leave `y` unchanged leave `p` unchanged, so adding stuttering steps does not help. The formula is false.
- How: `InstConstProphM` declares `CONSTANT Pi`, `VARIABLE x` and proves, legitimately, with `BY EEProphecy`
  `(Pi # {}) /\ [][\E i \in Pi : i = x]_x => \EE p : (p \in Pi) /\ [][x' # x /\ p = x /\ p' \in Pi]_<<p, x>>`
  (valid for a constant `Pi`; R1 section 3 shows it is false for a state-level `Pi`). `InstConstProph` instantiates
  `Pi <- {y}, x <- y`; the two premises are then trivially provable and the QED is modus ponens (SMT).
- Cause: `rule_prophecy` decides "Pi is a constant" with `level_at_most v.env0 "the set of predictions" 0 pi`, and
  `slevel` returns 0 for `Fresh (_, _, Constant, _)`. This is only meaningful if a constant can never be replaced by a
  state function. `Module.Elab.instantiate` (`src/module/m_elab.ml`, about line 575) applies any substitution to the
  theorems of the instantiated module without a level check (#213; the test
  `test/soundness_tests/instance_constant_primed_definition_test.tla` records "TLAPM accepts this invalid INSTANCE").
  The rule step is legitimate where it is checked; the wrong step is the INSTANCE.
- Scope of the problem [RUN, probe module deleted]: the default parser also accepts `c <- y'`,
  `Op <- LAMBDA a : a'`, `Op <- LAMBDA a : [](a = 0)` and `v <- y'` for a variable `v`. Every level condition of every
  rule that was satisfied in the instantiated module (SI of an assumption, level of `t`, `f`, `v`, `g`, `Pi`) can be
  falsified afterwards in the same way.
- #213 is a known upstream issue and is not in the out-of-scope list of this audit, so I report it; it is not a defect
  of `e_tquant.ml`.
- Suggested fix: reject, as SANY does, a non-constant expression substituted for a CONSTANT (and an expression of level
  above 1 for a VARIABLE) when the instantiated module is not a constant module. Until then, state in `TLAPS.tla` that
  the rules are sound only for modules that SANY accepts.

### F2 — SOUNDNESS (default parser only) — EEElim accepts an assumption that is an action: `slevel_enabled_lambda` allows a primed body (weakness W2)

- Files: `W2PrimeM.tla` (auxiliary), `W2Prime.tla`; control `W2PrimeDirect.tla`.
- Command: `tlapm --cleanfp --toolbox 0 0 W2Prime.tla` → `[INFO]: All 19 obligations proved.` [RUN, 3 times]
  The wrong step: line `<1> QED BY <1>1, EEElim` of theorem `A1`, `@!!status:proved`, `@!!prover:eeelim`.
- `--parser sany`: rejected (level error in the INSTANCE, and `[]` applied to an action in `A2`). [RUN]
- Statement proved (theorem `A2`, which mentions neither the instance nor ENABLED):
  `[](~(y' = y)) => ~(\EE u : E(u))` with `E(u) == [][~(u' = u) => y' = y]_u /\ []<><<~(u' = u)>>_u`.
- Counter-model: `y = 0, 1, 2, 3, ...`. `[](~(y' = y))` holds. `\EE u : E(u)` holds: `rho = 0, 0, 1, 1, 2, 2, ...` is
  stuttering-equivalent, and `u = 0, 1, 1, 0, 0, 1, 1, ...` changes exactly at the steps of `rho` that leave `y`
  unchanged, infinitely often.
- How: `W2PrimeM` has `CONSTANT c`, `VARIABLE x`, `D == ENABLED (x' = x /\ c # x)`. `I == INSTANCE W2PrimeM WITH
  c <- y', x <- y` gives `I!D` = `?EnabledWrapper(LAMBDA x_1 : x_1 = y /\ y' # y)` [RUN: printed by a refusal message].
  tlapm proves `I!D <=> ~(y' = y)` (`BY ExpandENABLED DEF I!D`, SMT). `A1 == ASSUME []I!D, \EE u : E(u) PROVE FALSE` is
  then proved with `<1>1. ASSUME NEW VARIABLE u, E(u) PROVE FALSE` (PTL, valid given `[]I!D`) and EEElim.
  `--debug tquant` shows `FACT ASSUMPTION visible always  SI: yes  WF: yes  []I!D`. `A2` follows by PTL.
- Control: `W2PrimeDirect.tla` is `A1` with the assumption written `[](~(y' = y))`. EEElim refuses it, and it is the
  only failing obligation (1/6). [RUN]
- Cause: `e_tquant.ml`, `slevel_enabled_lambda` (lines 614–619): the LAMBDA parameters are pushed as constants and the
  result is level 1 when `slevel env b <= 2`. After lambdification the primed variables are the LAMBDA parameters, so
  a correct body has level at most 1; a body of level 2 contains a prime that ENABLED does not bind, and the expression
  is an action. `si` then answers "yes" by its first clause (`l <= 1`). The design has the same error (1.1: "level 1 if
  its argument passes the ENABLED rule").
- What is needed to reach it: a prime inside the body. With legal input I could not produce one (`W2ParamShow.tla`:
  primes of `\EE`-bound variables, rigid bound variables, LET, CHOOSE are bound or removed; an operator parameter under
  a prime inside ENABLED stops tlapm with an error). So today the hole needs the illegal INSTANCE of F1, but the
  wrong verdict is the checker's, and it contradicts principle P5 ("unknown => refuse").
- Suggested fix: in `slevel_enabled_lambda` refuse unless `slevel env b <= 1`. The legal forms I looked at all have a
  body of level at most 1, including nested ENABLED and `(ENABLED A)'`, where the prime is outside the wrapper.

### U1 — UNJUSTIFIED — STATE / ACTION parameters in the assumptions of EEElim / AAIntro (weakness W5)

`ASSUME NEW ACTION A, [][A]_y, \EE x : E(x) PROVE ...`, `NEW ACTION A, []ENABLED A`, `NEW ACTION A, WF_y(A)`,
`NEW STATE s, [](s = 0)`, `NEW STATE s, [][s' = s]_y` all pass CleanCtx (`ProbeA2.tla` T5, T7–T11) [RUN].
The argument [ARG, R1 section 4.1] holds for the substitution-instance reading: an instance of `A` is an expression of
the context in which the theorem is used, and the bound `x` of `\EE x : F` and the `NEW VARIABLE x` of S are renamed
apart, so the instance of the assumption is SI and does not mention `x`. Under that reading I found no counter-model,
also when the parameter is declared after an eigenvariable of an enclosing step (the instance may mention that
variable, which is not the one being eliminated). Nothing in tlapm enforces the reading: a backend that instantiated a
second-order hypothesis semantically could choose an `A` that depends on the eliminated variable. I could not make
one do it (`NewConstProph2.tla`: Zenon, Isabelle, SMT and LS4 all fail to instantiate `NEW CONSTANT Pi` by the state
function `S == {y}`). Status: accepted shape, argument conditional on R1's open question 2.

### Completeness (natural valid uses that are refused)

- C1 `ComplInst.tla` / `ComplInstM.tla`: a lemma `ASSUME NEW VARIABLE h PROVE H(h) => G` of an instantiated module
  that has a module-level `ASSUME` is imported as `ASSUME K \in Nat, NEW VARIABLE h PROVE I!H(h) => I!G`; EEElim says
  "it does not start with NEW VARIABLE declarations". The same step is accepted inside the instantiated module (7/7).
  Most real specifications have an ASSUME on their constants, and refinement proofs go through INSTANCE.
- C2 `ComplMisc.tla` C3: a lemma with a constant parameter before the variable,
  `ASSUME NEW n \in Nat, NEW VARIABLE h PROVE H(h, n) => [](x = n)`: same refusal.
- C3 `ComplMisc.tla` C2: `[][~UNCHANGED vars /\ h' = h + 1]_<<h, vars>>` is refused by EEHistory (only `v' # v` is
  recognised; the distributed form `<<x', y'>> # <<x, y>>` is W10).
- C4 `ComplMisc.tla` C6: EEElim with `\EE h : [](h = x) /\ [](h = 0)` and a lemma whose hypothesis is
  `[](h = x /\ h = 0)`: refused, the hypothesis is not syntactically a conjunct of the body.
- C5 `ComplMisc.tla` C5: EEClock with one more conjunct `[](t \in BOOLEAN)`: refused (derivable with EEElim +
  EEIntro, three more steps).

### Documentation

- D1 The message for a formula that is too large after unfolding is "internal error
  (Tlapm_lib__Util.Internal_timeout)" (`Blowup.tla`, 26 nested doublings, refused after about 5 s). It is a refusal,
  not a crash, but the user cannot tell what to do (W12).
- D2 `TLAPS.tla` and DESIGN.md 1.1 describe the ENABLED wrapper as a state predicate without condition (see F2).

### Pre-existing, not caused by the rules

- `CrashDoublePrime.tla`: `(x')'` anywhere in a module fails `assert (arg_level <= 1)` at `src/expr/e_levels.ml:502`
  during elaboration; same with `/home/user/ee-work/run-main/tlapm`. The checker is never reached.
- An INSTANCE of a module in which an operator parameter occurs under ENABLED stops tlapm with "Oops, this seems to be
  a bug in TLAPM" (a deliberate soundness error of `E_action`, badly reported).

## 2. Coverage: what was attacked and held

### 2.1 Part A — `slevel`, `si`, `wf`, `safepos`, `param_free`, `check_assumptions`

Method: `gen_probe.py` builds one theorem `ASSUME <candidate>, \EE x : E(x) PROVE FALSE` per candidate, with
`<1>1. ASSUME NEW VARIABLE x, E(x) PROVE FALSE  OMITTED` and `<1> QED BY <1>1, EEElim`; only the acceptance of the
rule step is read (`summarize.py`). 83 candidates in `ProbeA1.tla` (44) and `ProbeA2.tla` (39). [RUN]

Refused, as they must be (each is stuttering-sensitive or not analysable):
`[](y' # y)` direct, through LET, through a bounded `\A`, CASE, IF, a set comprehension compared to a set, a function
constructor applied, a tuple component, a record field, EXCEPT, `~UNCHANGED y`; `[]<<TRUE>>_y`; `<>[FALSE]_y`;
`WF_(y')(..)`, `SF_(y')(..)` (the subscript/action order of `Fair` is read correctly); `[]((y = 0)' \/ TRUE)`;
`[](A \cdot B)`; `\EE q : y' # y` and the same under `~`, under `\AA`; a nested ASSUME with constants only whose
conclusion or hypothesis is an action; a nested ASSUME with a primed domain; `[](Cop(y') # y)` and `[](Cop(y) # Cop(y)')`
for a declared constant operator; `\A i \in {y'} : [](i = i)`; `\E c : [](y' # c)`; `[][..]_(z')`; `[][ [](..) ]_z`;
`[](([](y = 0)) = TRUE)`; `[](y' # "a")`; `[]P /\ action`; `action ~> P`; `[]<>(y' # y)`; `[][UNCHANGED y]_<<y, y'>>`;
`-+->`; `[]({y}' = {0})`; `[]((ENABLED ..)')`; `NEW ACTION A, []A`; `NEW STATE s, [](s' = s)`; `NEW TEMPORAL T` with
`T`, `[]T`, `T \/ ~T`; operator-shaped `NEW ACTION A(_)`, `NEW STATE s(_)`, `NEW TEMPORAL T(_)`;
a constant operator applied to a temporal formula; domains `{y'}`, `{y}'`, `[{0} -> {y'}]` of a declared constant;
`NEW VARIABLE w, [](w' = w)`; nested ASSUMEs that declare a variable, a STATE or ACTION parameter, or contain such an
ASSUME, also when everything in them is state-level (D2).

Accepted, and SI indeed: `[][y' # y]_z`, `WF_y(y' # y)`, `[]ENABLED (y' # y)`, `[]<><<TRUE>>_y`,
`[][TRUE]_y /\ []<><<y' # y>>_y`, `\A i \in {0} : [][y' # y + i]_z`, `\A i \in {z} : [](i = i)`,
`<>(ENABLED <<y' = 1>>_y)`, `[](c(y) = 0)` and `[][c(y') = 0]_y` for a constant operator, `NEW c \in {y}`,
`NEW VARIABLE w, [](w = 0)`, a nested ASSUME with `NEW CONSTANT u \in {w}`, and the parameter cases of U1.

`PrimeDrop.tla` (12 forms): second-order operators with `LAMBDA a : a' # a`, LET, CHOOSE under a prime, a definition
applied twice (`y''`), primed constants and STATE parameters: the unfolded goal printed by the refusal always shows
the primes; none is lost before the level function runs. [RUN]

Lambdified ENABLED (W2) with LEGAL instantiations (`W2ParamShow.tla`, and a deleted probe with
`ENABLED (UNCHANGED <<x, y>>)`, `ENABLED ([x' = 1]_y)`, nested ENABLED under a prime, ENABLED of `\cdot`,
`ENABLED <<..>>_v`, with `x <- u + w`): the bodies never contain a prime; `(ENABLED A)'` has the prime outside and is
refused under `[]`; the `\cdot` wrapper is refused ("application that cannot be analysed"). [RUN]

Module-level `ASSUME` / `AXIOM` (W4): `y = 0`, `[](y = 0)`, `Cop(y) = 0`, a bounded quantifier over `{y}`, `ENABLED`,
LET, a defined operator applied to `y`, `\EE q : q = y` are all rejected ("Assumptions must be level 0"). [RUN]

`NEW VARIABLE w \in S` is a parse error with the default parser. [RUN]

Constructor by constructor [READ]: `Ix` (Flex 1; Fresh by kind; Unknown, operator without arguments, definition,
fact: refuse), `String`/`Num` 0, bare `Internal` only for the constant symbols, `Opaque` refuse, `Apply` of a builtin
(`Prime`, `UNCHANGED` need <= 1 and give 2; `ENABLED` needs <= 2 and gives 1; `\cdot` 2; `[]`, `<>`, `~>` refuse level
2; `-+->`, `StrongPrime`, `Irregular`, TLC operators, `Box false` refuse; `Unprimable` only on a constant), `Apply` of
a declared constant operator (maximum of the arguments, temporal argument refused), any other application refuse,
`If`/`List`/tuples/sets/records/`Except`/`Case`/`FcnApp`/`Dot`/`Arrow` by `combine` (2 next to 3 refuse), `Quant`
(maximum with the domains), `Tquant` (body not 2, result 3), `Choose`/`SetSt`/`SetOf`/`Fcn` (temporal part refuse),
`Sub` 2 and `Tsub`/`Fair` 3 with action <= 2 and subscript <= 1, `Sequent` by parts, `Lambda` outside an application,
`At`, `Bang`, tuple declarations refuse. The only wrong verdict I found is the ENABLED wrapper (F2).

`si` [READ]: a formula accepted at level 3 is built from state-level leaves, `Tsub`/`Fair` leaves with strict levels,
Boolean connectives, IF with a state-level condition, CASE, `[]`/`<>`/`~>`, rigid quantifiers with state-level domains,
`\EE`/`\AA` with SI body, and constant-only nested ASSUMEs. Each clause is semantically SI (R1 Lemma B); I found no
clause that R1 did not cover.

### 2.2 Part B — the exact shapes each checker accepts [READ], and their justification

All formulas are compared after `unfold` (D1); "available" = conjuncts of the visible facts (assumptions or proved,
any time flag) + conjuncts of the antecedent of a goal `A => G0` (split once); `TRUE` is always available.
A candidate S is a VISIBLE, TAGGED fact whose unfolded form is a sequent `Flex+ ; Fact*`, with its conclusion split once.

- **rule_eei_var**: goal `[A =>] \EE xs : F`; some list of pairwise distinct context `Flex` positions, none in
  `tops(\EE xs : F)`, such that every conjunct of `F[vs/xs]` is available; `param_free(F)`; `wf(\EE xs : F)`.
  No condition on the context or on A. Sound by renaming (R1 Lemma C); A may be an action. [ARG]
- **rule_eei_eq**: goal `[A =>] \EE xs : F`, `F` split once into `fa => fc`; S with as many variables, conclusion `fc`;
  each hypothesis of S is `[](xi = t)` / `[](t = xi)` with `t` free of the xs (exactly one per xi, `slevel t <= 1`),
  or a conjunct of `fa` (D4), or a side hypothesis (free of the xs — checked by `lower k` on the unfolded formula —
  and available). Then `wf(goal)`, `wf(antecedents)` (D5), `wf_ctx`. Sound pointwise: `tau := sigma[xs := ts]` has the
  same length, so action-level assumptions and antecedents transfer; to show `fa => fc` at `tau` assume `fa`. [ARG]
  The freshness of x for the side hypotheses IS still checked with D4: only conjuncts of `fa` may mention x.
- **rule_eee**: goal `[A =>] G0`; an available `\EE xs : F`, or `B => \EE xs : F` with conj(B) available; S with as many
  variables, conclusion free of them and equal to `G0`, each hypothesis a conjunct of `F` (D3: a subset) or a side
  hypothesis; `wf(E)`; `si`+`wf` of `G0` and of each antecedent; `clean_ctx`. Sound by R1 section 3; D3 only weakens
  what S needs. Side hypotheses that are proved facts of level 2 hold at `tau` by INV. [ARG]
- **rule_aai**: goal `[A =>] \AA xs : F`, `F` split into `fa => fc`; S with conclusion `fc`, hypotheses conjuncts of
  `fa` (D4) or side hypotheses; `wf(goal)`; `si`+`wf` of antecedents; `clean_ctx`. [ARG as R-EEE]
- **rule_aae**: an available `\AA xs : F`; the goal after splitting — or, if that fails and there is an antecedent,
  the whole goal (D12) — equals `F[vs/xs]` for fresh distinct context variables; `param_free(F)`; `wf(\AA xs : F)`.
  D12: if `G0` is an instance then `A => G0` holds; if the whole goal is an instance it holds. [ARG]
- **rule_history**: goal `[A =>] \EE h : I /\ N` (two conjuncts, either order), `I` is `h = f` or `f = h` with `f`
  free of `h`, `N` is `[][c1 /\ c2]_<<..>>`, the subscript a tuple with exactly one component `h` and the others free
  of `h`; `v0` is the single other component, or `<<it>>`, or the tuple of the others (D7); one conjunct is
  `v0' # v0` / `v0 # v0'`, the other `h' = g` / `g = h'`; `slevel f <= 1`, `slevel v0 <= 1`, `slevel g <= 2`,
  `safepos h g`; `wf(goal)`. `A` is ignored (the conclusion is valid). `ProbeHist.tla`: 46 shapes, 13 accepted
  (H01, H06, H11, H12, H22, H23, H27, H30, H31, H40, H46, H49, H50), all valid by the recursion
  `h0 = f`, `h(n+1) = g(h(n), s(n), s(n+1))` on the steps that change `v0`; refused: `h'` in `g` direct, through a
  definition, LET, CHOOSE, a function constructor, a constant operator, UNCHANGED, `[A]_h`, `\cdot`; `h` under ENABLED
  primed or not; `h` in `f` or in the subscript `v`; `f` of level 2; missing `v' # v`; other subscripts; extra
  conjuncts in the action or in the body; `<>`, `<<..>>_`, `\AA`, `~\EE`, two bound variables. [RUN]
- **rule_clock**: goal `[A =>] \EE t : c1 /\ c2 /\ c3`, exactly three conjuncts, containing `t = FALSE` (either
  orientation), `[][t' = ~t]_t`, `[]<><<t' = ~t>>_t` (equations in either orientation). Valid: `t(n) = (n odd)`.
- **rule_prophecy**: goal `[A =>] \EE p : I /\ N`; `I` is `p \in Pi`, `Pi` free of `p`; `N` is `[][..]_<<..>>` with the
  subscript as in R-HIST; one conjunct `v0' # v0`; the rest is either exactly one `IF C THEN a ELSE (p' = p)` with `C`
  free of `p` (guarded) or a list of conjuncts (unguarded); among the conjuncts exactly one `p' \in Pi` and at least
  one other; the premises `Pi # {}` and `[][ [C =>] \E p \in Pi : rest ]_v0` are available (D6: facts or antecedents);
  `slevel Pi = 0`, `slevel v0 <= 1`, `slevel C <= 2`, `slevel rest <= 2` with `p` rigid, `safepos p rest`; `wf(goal)`.
  I redid the argument of W6 [ARG]: let `k(n)` be the least `k >= n` whose step changes `v0` and satisfies `C`;
  `p(n) := CHOOSE i \in Pi : rest(i)` on step `k(n)`, a fixed element of `Pi` if there is none. A step that leaves
  `v0` unchanged, or changes it with `C` false, has `k(n) = k(n+1)`, so `p' = p`: stuttering on `<<p, v0>>` in the
  first case, the ELSE branch in the second. A step that changes `v0` with `C` true has `k(n) = n`: the premise gives
  an `i`, `rest(p)` holds because `p` only occurs where it denotes its current value, and `p(n+1) \in Pi`.
  `C` and the premises cannot mention `p` (bound); antecedent premises are used at the current behaviour only.
  `ProbeProph.tla`: 29 shapes, 6 accepted (P01, P02, P16, P25, P27 with the false premise `{} # {}`, P29), all valid;
  refused: no nonemptiness premise, state-level `Pi`, other subscript in the premise, `p'` or ENABLED or UNCHANGED over
  the prediction, two or zero memberships, no `P`, other set in the action or in the initial condition, wrong ELSE
  branch, guard on one side only, temporal guard, unbounded or different premise, `p` missing from or duplicated in
  the subscript, no `v' # v`, disjunction instead of IF. [RUN]

Further points of the lens:
- R-EEE with side hypotheses that mention the eigenvariable indirectly: a definition is unfolded before `lower`, an
  ENABLED mentions the variable syntactically, an operator parameter cannot mention a variable declared after it
  (U1). No acceptance found.
- Goal antecedents that are actions: refused by EEElim and AAIntro (`check_si`), accepted by EEIntro and AAElim, where
  they are harmless (same-length behaviour). Antecedents cannot mention a variable of S or a bound variable.
- R-EEI-eq where S is proved under an assumption that is not SI: accepted (only `wf_ctx`), and sound, since no
  stuttering is involved.
- W9 (WF of E in R-EEE): no test in which it is the only failing condition was built; I agree that under P3 the
  argument does not use it.

### 2.3 Time discipline (W7)

[READ `src/proof/p_gen.ml`, `src/expr/e_temporal_props.ml`] The scope flag only goes from Always to Now, and it does so
as soon as a step assumes a fact that `compute_time` does not find box-closed or declares a bounded constant. Hence in
an Always scope every Fact of the context is Always, and the obligation of a rule step is valid at every suffix; an
`\EE` formula that is an ASSUMPTION is not box-closed for `compute_time` (no clause for `Tquant`; the dump shows
`now` for an assumed `\EE h : [](h = 0)`), so EEElim on an assumed `\EE` happens in a Now scope. A goal antecedent gives an implication, whose box is valid. I found no way for a rule step to
see a Now fact while its result is recorded Always, short of a wrong `box_closure` verdict (out of scope).
Two concrete attempts, both failing exactly at the PTL step that needs the box [RUN]:
- `TimeNowEq.tla`: R-EEI-eq with the side hypothesis `y = 0` (a Now assumption); the rule step is proved, the step
  `[](\EE x : ..) BY <2>2, PTL` fails (1/16).
- `TimeAlwaysAnt.tla`: the Now premise as a goal antecedent in an Always scope; the QED by PTL fails (1/10).

### 2.4 Other attacks that held

- `NewConstProph2.tla`: the prophecy rule proved for `NEW CONSTANT Pi`; no backend (default, PTL, Isa) proves the
  instance with the folded state-level `S == {y}` (3 failing obligations, the rule step proved).
- INSTANCE of a module with an `ASSUME`: the instantiated assumption is not a free fact, and the theorems are imported
  with it as a hypothesis (deleted probe; `y = 0 BY I!T` fails with both parsers).
- Legal instantiation `v <- state function` of rule-proved theorems: [ARG] validity is preserved because ENABLED is
  lambdified before the substitution; I found no rule condition that depends on a module variable remaining a variable
  after a legal instantiation.
- The documentation examples of `TLAPS.tla` (`DocExamples.tla`): 8/8 with both parsers.
- `Blowup.tla`: refusal after the internal timeout, no hang.

## 3. Not covered

- `unfold` (index arithmetic, W1), `eq`, the provenance tag sites and laundering (other lenses); I only used them.
- Backends on rule results: PTL atoms, nested `NEW VARIABLE` sequents, ENABLED expansion by name, substitutivity,
  `box_closure`, fingerprints, parametrised INSTANCE — out of scope by the brief.
- The semantic (non-substitution) reading of STATE / ACTION / TEMPORAL parameters (R1 open question 2); see U1.
- Non-Boolean guards `C` in R-PROPH (the meaning of `IF C` and `C => ..` for a non-Boolean `C`).
- `--parser sany` beyond: the two findings (rejected by SANY), `DocExamples.tla` (accepted). The probe batteries are
  full of level-incorrect formulas and cannot be loaded by SANY.
- R-TICK / R-STUT (not implemented). A false theorem from W9. A systematic search for other frontend rewritings that
  reach the checker in a form whose meaning it has to guess (I looked at lambdified ENABLED / `\cdot` and `Unprimable`).

## 4. Files kept in the scratch directory

| File | Role |
|---|---|
| `InstConstProph.tla`, `InstConstProphM.tla` | F1 |
| `W2Prime.tla`, `W2PrimeM.tla`, `W2PrimeDirect.tla` | F2 and its control |
| `ComplInst.tla`, `ComplInstM.tla`, `ComplMisc.tla` | completeness C1–C5 |
| `TimeNowEq.tla`, `TimeAlwaysAnt.tla`, `NewConstProph2.tla`, `W2ParamShow.tla` (+ `W2ParamM.tla`), `PrimeDrop.tla` | the five most instructive failed attacks |
| `ProbeA1.tla`, `ProbeA2.tla` (+ `probeA1.txt`, `probeA2.txt`, `gen_probe.py`, `summarize.py`), `ProbeHist.tla`, `ProbeProph.tla` | probe batteries of section 2 |
| `DocExamples.tla`, `Blowup.tla`, `CrashDoublePrime.tla` | documentation examples, timeout, pre-existing crash |
| `run.sh` | runner (`./run.sh File.tla [--parser sany] [--debug tquant]`) |
