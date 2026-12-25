# Red team, round 4: the four commits a2839402, a7588ed7, 756f8770, a75d712b

Binary `run-int` (the four fixes), `run-audit3` (before), `run-main` (upstream). Scratch: `/home/user/ee-work/redteam4/last-fixes/` (`./run.sh int|audit3|main Module [sany]`, outputs in `out/`).
Tags: [RUN] observed, [READ] from the source, [ARG] hand argument. About 66 runs of tlapm. The test suites were not run.

## 0. Verdicts

| Commit | What it changes | Complete? |
|---|---|---|
| a2839402 (LET in `is_leibniz`) | right, no wrong refusal found | no: P1, an operator with a back-end pragma is still taken for Leibniz (default parser only) |
| a7588ed7 (WF/SF expanded late) | right | no gap found |
| 756f8770 (LET functions) | right | no gap found |
| a75d712b (prime, [], <>) | right | no: H1 (`Op(G)` by name) and E1 (ENABLEDrewrites) have the same cause as R2 and are open |

H1, E1 and P1 are older than the commits: upstream proves the same modules. The commits introduce no false theorem that I found.
"Completely proved" below: `All N obligations proved`, exit code 0, no OMITTED, AXIOM or module-level ASSUME.

## 1. Findings

### H1. SOUNDNESS. A non-Leibniz operator passed by its name to a hidden second-order operator

`last-fixes/HO3.tla`:

    ---- MODULE HO3 ----
    EXTENDS TLAPS
    VARIABLE x
    G(u) == ENABLED (x' # u')
    H(u) == TRUE
    Op(F(_)) == F(x)
    THEOREM C == ASSUME NEW P(_), NEW Q(_), \A c : P(c) = Q(c) PROVE Op(P) = Op(Q) BY DEF Op
    THEOREM L == \A c : G(c) = H(c) BY ExpandENABLED DEF G, H
    THEOREM T == Op(G) = Op(H) BY L, C, Isa
    THEOREM N == ~Op(G) BY ExpandENABLED DEF Op, G
    THEOREM Bad == FALSE BY T, N DEF Op, H
    ====

[RUN] `All 12 obligations proved`: run-int 2 times with the default parser and 2 times with SANY; upstream once with the default parser. `T` is proved by Isabelle.

Counter-model [ARG], any behavior:
- `C` is valid: P and Q are constant operators, `c := x` gives P(x) = Q(x).
- `L` is valid: for a constant c, G(c) is ENABLED (x' # c), TRUE.
- `N` is valid: Op(G) is G(x), that is ENABLED (x' # x'), FALSE.
- `T` is false: Op(G) is FALSE and Op(H) is TRUE.

Variants:
- `HO1.tla`: `G(u) == u'`, `Op(F(_)) == F(y)`, conclusion `y' = y`. All 8 proved, default parser and SANY, and upstream [RUN, once each]. False for y = 0, 1.
- `HO5.tla` (+ `S2M.tla`): R2 again, with `Op(I!D)` instead of `Op(LAMBDA a : I!D(a))`; conclusion `z' = 1`. All 11 proved, 2 times with each parser [RUN]. So the finding that a75d712b answers is closed for LAMBDA only.

Cause [READ]. `coalesce_modal_visitor#apply`, `src/frontend/coalesce.ml:645-660`: an argument stays in the first-order formula if `get_substitutive_arg` holds for its position.
`Op` is substitutive in F (F is not under a prime in its body), so `Op(G)` stays and `G` is an ordinary constant of type c => c for Isabelle.
The declaration `NEW P(_)` of a cited lemma is then instantiated by `G`, and `\A c : G(c) = H(c)` is used as equality of the two operators. Both steps are correct only if G is Leibniz.
`LAMBDA a : G(a)` is now refused by `is_rigid`; the same operator written `G` never reaches this test: the flag of the position answers first, and `G` is not applied.

Suggested fix. An argument that is itself an operator must be Leibniz in all its parameters: a defined operator with all flags true, or a declared operator of kind Constant.
Otherwise treat it as an argument at a non-substitutive position: `add_expr` in the key, not `add_hole`.
The test is needed in three places: `apply` (coalesce.ml:650), `coalesce_operator` (coalesce.ml:586) and `prime_distributes` (action.ml:131), because `Op(G)'` becomes `Op'(G')`, where the head is not an `Ix` any more.
Two nearby shapes were not proved, reason not established: the primed form (`HO4`, 4 methods) and `NEW STATE P(_)` instead of G (`HO6`, 3 methods) [RUN]. They have the same defect in principle [ARG].

### E1. SOUNDNESS. ENABLEDrewrites takes a LAMBDA parameter for a state predicate

`last-fixes/RW1.tla`:

    ---- MODULE RW1 ----
    EXTENDS TLAPS
    VARIABLE x
    Op(F(_)) == F(x' = 1)
    THEOREM T == Op(LAMBDA a : ENABLED a) = Op(LAMBDA a : a) BY ENABLEDrewrites
    THEOREM E == ENABLED (x' = 1) BY ExpandENABLED
    THEOREM Bad == x' = 1 BY T, E DEF Op
    ====

[RUN] `All 7 obligations proved`: run-int 2 times with each parser; upstream once with the default parser.

Counter-model [ARG]: a step with x' = 0. `Op(LAMBDA a : ENABLED a)` is ENABLED (x' = 1), TRUE; `Op(LAMBDA a : a)` is `x' = 1`, FALSE. So `T` is false. `E` is valid.

Cause [READ]. `enabled_rewriter`, `src/expr/e_action.ml:2546`, visits the body of a LAMBDA and decides by the level alone, which is 0 for a parameter:
- line 2741: `ENABLED a --> a` when the level of `a` is at most 1 (the case above);
- line 2564: the domain of `\E`; line 2638: the condition of IF; line 2668: the conditions of CASE;
- lines 2754 and 2773: `ENABLED (x' = t) --> TRUE` and `ENABLED (x' \in t) --> t # {}`. [RUN] `RW2` T3: `Oq(LAMBDA a : ENABLED (x' = a)) = Oq(LAMBDA a : TRUE)` with `Oq(F(_)) == F(<<x'>>)` is proved; it says that some v equals <<v>>.

ExpandENABLED refuses the same parameter (`check_wrapper_parameters` and the `Unknown` case of `auto_expansion_of_defs`), and `collect_vars` answers None for it. Only the level tests miss it.
Suggested fix: in these six tests also require `not (has_free_unknown cx e)` (e_action.ml, already used by `drop_rigid_primes`).

### P1. SOUNDNESS, default parser only. An operator with a back-end pragma passes `is_leibniz`

`last-fixes/BP1.tla`; `MF` is `CONSTANTS a, b, F(_)`, `THEOREM L == a = b => F(a) = F(b)`:

    ---- MODULE BP1 ----
    EXTENDS TLAPS
    VARIABLES x, y
    P(u) == u' (*{ by (prover:"smt3") }*)
    J == INSTANCE MF WITH a <- x, b <- y, F <- LAMBDA u : P(u)
    THEOREM Bad == x = y => x' = y' BY J!L DEF P
    ====

[RUN] `All 2 obligations proved`, 2 times on run-int, once on audit3 and once on upstream. SANY reads the pragma as a comment and refuses the instance ("A non-Leibniz operator substituted for 'F'").
Counter-model [ARG]: x = y = 0, x' = 0, y' = 1.
Cause [READ]: `src/expr/e_substitutive.ml:84`. The case for an applied definition matches `Operator` only; `Bpragma` falls to `super#expr`, which visits the argument as if every position were substitutive. `is_leibniz` itself handles `Bpragma`, but only when the operator is given by its name.
A pragma on an operator with parameters is unusual, so the practical weight is low.
Suggested fix: match `Operator (_, op_expr) | Bpragma (_, op_expr, _)`, and let every other kind of definition set `r := false`.

## 2. What held

**(1) a2839402**
- Refused, as they must be [RUN, default parser], `BL1`-`BL6`: a prime in a LET function; a chain `t == u`, `s == t`, `r(w) == w'`; ENABLED in a function with two bounds; a LET operator with an operator parameter applied to `LAMBDA w : w'`; a prime of `G(v)`; a chain of two definitions that exchange their parameters (`N2(p, q) == LET s == p IN N1(q, s)`).
- Accepted, as they must be [RUN]: `OK2` (`N2(1, u)`, the other position of the same chain, so the order of the flags is right) and `OK1`, both parsers for `OK1` (built-in operators, `Len`, `1..u`, a LET function with a LET operator, a set constructor with a bound variable, a named operator).
- `F <- \cdot`: refused by SANY, not accepted by the default parser ("Operator not found") (`CD1`) [RUN].
- [READ] `scons body (shift 0)` is the substitution of `let_normalize`; `n_args - 1 - i` agrees with `compute`, where index 0 is the last parameter.

**(2) a7588ed7**
- `WR1` (one level of INSTANCE) and `WR2` (two levels), `x <- y \ y` [RUN, default parser]: a WF or SF helper used directly, through a LET operator, through a second-order operator (by a LAMBDA and by its name), with an operator applied in the action, under `[]<>ENABLED ... =>`, below `\A` with a LET, with an outside argument `y' = y`, through a second helper, and in the statement of a theorem.
  No printed obligation contains a WF or SF that is left; the forms of the ENABLED that I read bind the variable.
- [READ] every use of `expand_def` in the pass goes through `expand ()`, and its result is visited again, so nested helpers get the same rewriting.

**(3) 756f8770**
- `SM` with seven definitions at one, two and three levels of INSTANCE (`S1a`, `S2a`, `S3a`; the last also with SANY) [RUN]: functions with one and two bounds, a function in a function, a LET operator around and inside a function, `@` of EXCEPT inside, a function in a constructor, a constant of the module.
  At each level 5 of the 7 right values are proved, and none of the 7 values with exchanged variables. The other two (D1, D3) are printed correctly but have two bounds: no back-end evaluates `[i \in S, j \in T |-> e][a, b]`, also in a plain module and with upstream (`MB`).
- `SK`, a recursive function `q[n \in {0, x}] == ... q[0] ...` after three levels: the right equation is proved, the exchanged one is not, both parsers [RUN].
- On run-audit3 `S3a` proves 0 of 14, so the battery sees the old defect [RUN].
- Plain modules with tuple bounds in or on a LET function: no change from audit3 and upstream (`TP1`, `TP2`) [RUN]. A module with such a LET function still cannot be instantiated (`iter_concrete` abort): known, C1 of round 3; I did not rerun it on audit3.

**(4) a75d712b**
- `RP` [RUN, default parser]: 8 false theorems, 8 failures; 3 valid ones, all proved. Contents: `D(p, q, r)` that is Leibniz in p and r only, with and without prime; `Ap(F(_), u) == F(u)` with a non-Leibniz F; `(Op(LAMBDA a : G(a)))'`; `NEW STATE P(_)` with `P(5)'` and `P(y)'`.
- `PL1` F1-F4 [RUN]: `[](a = 1)`, `<>(a = 1)`, a hidden `G(a)`, and `[](\A i \in a : ...)` under a LAMBDA: not proved.
- [READ] The level of a prime is always 2 and that of ENABLED at least 1, also over a parameter. So "level 0 definition: drop the prime" (action.ml:173) is correct. The variables bound by `\E`, CHOOSE and set constructors are rigid, and are rightly not counted by `has_free_parameter`.
- [READ] PTL coalesces with `closed = true`: the parameter and every declaration are part of the name of the symbol. ENABLEDrules and ENABLEDaxioms look at the top of the goal only, where no LAMBDA parameter is free. `E_constness` calls a LAMBDA parameter constant, but an application is constant only if the operator and the LAMBDA both are, which is correct.

**Completeness.** `CMP`, 14 valid theorems (15 obligations) with primes over hidden definitions with arguments, second-order operators, `NEW STATE X(_)`, set constructors: 14 obligations proved on run-int and 14 on audit3 [RUN]. The one that fails is V14, where PTL would have to instantiate a `\A`.
`OK1`: constant modules with LET operators are still accepted. I found no valid proof that is lost.
`INSTANCE` in a proof step (`NS1`, `NS2`) stops with `Module.Elab.anon#defns`; so `is_leibniz` answering true for a `NEW STATE P(_)` is not reachable that way.

## 3. Not covered

- The test suites and the examples.
- RECURSIVE operators, `-+->`, the rules of `e_tquant.ml` on operators passed by name, THF, and the SMT encoding of operators as arguments (only through the runs above).
- `e_level_comparison.ml` was read, not attacked: a theorem about `NEW STATE P(_)` can be renamed to a non-Leibniz definition, which is right as long as no back-end proves that `P(_)` is Leibniz.
- Batteries `RP`, `WR*`, `BL*`, `PL1`, `CMP`, `S1a`, `S2a` ran with the default parser only.
