# Red team 3, lens "time flags, AAElim, rules and instantiated ENABLED"

Tree /home/user/wt/audit3 (13e7795b), binary `run-audit3`. "Upstream" is `run-main` (its own library). "Before" is `run-audit2`.
Tags: [RUN] observed, [READ] from the code, [ARG] hand argument.
Scratch: `/home/user/ee-work/redteam3/time-rules/` (`a` .. `f` hand-written modules, `gen` battery, `run.sh BIN DIR Mod...`, `SANY=1` adds `--parser sany`).
The scratch hand modules were run about 175 times (more than the 60 suggested; most runs take about 1 s).

**Result.** I did not break the three things I was asked to attack (the time flags and constancy marks after INSTANCE, AAElim, the rules on the new forms of ENABLED).
Next to them, in the check that decides which instance of a constant module is legal, there is one soundness hole: `THEOREM FALSE` in one file, 10/10 obligations, both parsers, also in upstream.

## 1. Findings

### T1 (SOUNDNESS; SANY: yes; upstream: yes). A LET hides from `is_leibniz` that an operator is not Leibniz

`f/LZS.tla`:

    ---- MODULE LZS ----
    EXTENDS TLAPS, Integers
    ---- MODULE A ----
    CONSTANTS a, b, F(_)
    THEOREM L == a = b => F(a) = F(b)  OBVIOUS
    ====
    ---- MODULE B ----
    EXTENDS TLAPS, Integers
    VARIABLES x, y
    F(u) == LET t == u IN ENABLED (x' = 0 /\ t' = 1)
    J == INSTANCE A WITH a <- x, b <- y, F <- F
    THEOREM T == x # y
      <1>1. x = y => F(x) = F(y)  BY J!L
      <1>2. ~F(x) /\ F(y)         BY ExpandENABLED DEF F
      <1> QED BY <1>1, <1>2
    ====
    VARIABLE z
    N == INSTANCE B WITH x <- z, y <- z
    THEOREM FALSE  BY N!T
    ====

Command: `tlapm --cleanfp --toolbox 0 0 [--parser sany] LZS.tla`. Output: `All 10 obligations proved`, exit code 0, no OMITTED, no axiom.
LZS was run twice with each parser on run-audit3 and once with each parser on upstream; the three-file version `LZN` / `LZF` twice in all four combinations: always completely proved [RUN].

Smallest false theorem (`f/LZ1.tla`; `MF.tla` is module A above):

    J == INSTANCE MF WITH a <- x, b <- y, F <- LAMBDA u : LET t == u IN t'
    THEOREM x = y => x' = y'  BY J!L

`All 2 obligations proved` with both parsers, for run-audit3, run-audit2 and upstream [RUN]. The same with a named operator (`LZ2`) and with `LET t(w) == <<u, w>> IN t(1)'` (`LZ4`) [RUN].

Counter-model of LZ1: a step with x = y = 0, x' = 0, y' = 1. Counter-model of `B!T` (x # y): the state x = y = 0. There F(x) is
ENABLED (x' = 0 /\ x' = 1), FALSE, and F(y) is ENABLED (x' = 0 /\ y' = 1), TRUE, so <1>1 (`x = y => F(x) = F(y)`) is false; <1>2 is true.
A!L is valid, for F a function of the value of its argument; F here is not one, so the instance is not legal.

Cause [READ]. `src/module/m_elab.ml:280` (`check_substitution_levels`) refuses an operator that is not Leibniz, by `Expr.SubstOp.is_leibniz` (`src/expr/e_substitutive.ml:172`).
The visitor `compute_substitutivity_array` (line 47) marks the parameter when it finds its index under a prime, ENABLED, [] etc.
It has no case for `Let`. In `LET t == u IN t'` it visits the definition `t == u` outside of any prime, then `t'`, where the index is that of `t`, not of `u`.
The class assumes that LETs have been expanded; this holds in the back-ends (`E_elab.let_normalize` runs before `compute_subst`), not here, where the operator comes from an INSTANCE statement.
Without INSTANCE the same operator is handled correctly: `x = y => G(x) = G(y)` with G hidden is not proved (`LZ3`, 1/3 fails) [RUN].
SANY does not help: it refuses `F <- '` as non-Leibniz (`BO1`) but accepts the LET [RUN].
Upstream has no such check at all (fix1b added it), so there the direct form `F <- LAMBDA u : u'` is open as well [READ fix1b-report].

Fix, tried in a private copy: in `expr` of the class, substitute the definitions of a LET before visiting the body, and give up on anything else:

    | Let ([], body) -> self#expr scx body
    | Let ({core=Operator (_, body)} :: dfs, rest) ->
        self#expr scx (E_subst.app_expr (E_subst.scons body (E_subst.shift 0)) (Let (dfs, rest) @@ e))
    | Let _ -> r := false

With it LZ1, LZ2, LZ4 and LZS are refused ("A non-Leibniz operator substituted for 'F'", exit code 3; LZS also with SANY), and a Leibniz LET operator (`LZG`) is still accepted with both parsers [RUN].
I did not run the test suites with this patch.

Other shapes tried against the same check, all refused [RUN]: a label, EXCEPT with `@`, CASE with UNCHANGED, a function body, the domain of a quantifier, a second-order operator applied to a LAMBDA with a prime,
a LET INSTANCE, `\EE`, [], <>, ~>, WF, [A]_v (`BQ*`, `F13`-`F20`), and operators of an instance that contain the new forms of ENABLED and \cdot, directly, through another definition, through a parametrised instance (`F1`-`F12`).
In a module that is not constant the operator of T1 is refused by its level (`LZ5`) [RUN].

### T2 (CRASH; upstream: yes). Citing a theorem of a parametrised instance whose module has an ASSUME stops tlapm (default parser)

`e/PD3.tla` (`MA` has `CONSTANTS c, d`, `ASSUME Ax == c = 1`, `THEOREM L == c = 1`):

    I(a, b) == INSTANCE MA WITH c <- a, d <- b
    THEOREM T3 == I(1,3)!P BY I(1,3)!L DEF I!P, I!Ax

Output: `Error: Invalid number of arguments ... Failure("Expr.Levels: ARITY")`, exit code 3; the same with an unnamed ASSUME (`PD11`, `PD12`); upstream the same [RUN].
Cause [READ, not traced in a debugger]: `localize` turns the theorem and the assumption into `LAMBDA a, b : ...` (`lambdify`), then `localize_axioms` (m_elab.ml:28) puts the assumption, a LAMBDA without arguments, in front of the theorem, outside of its LAMBDA.
The theorem name is then a sequent and not an operator with two parameters. This matters for the canonical shape `Inner(q) == INSTANCE M` when M has an ASSUME.
With SANY there is no crash, but the argument is lost: the fact becomes `ASSUME LAMBDA a, b : a = 1 PROVE LAMBDA a, b : a = 1`, its support obligation is trivial, and Zenon and Isabelle do not use it (`FALSE BY I(2,3)!L` fails) [RUN].
This formula has no meaning; I found no way to use it.
Fix: when the instance has parameters, put the assumption, applied to the parameters, inside the LAMBDA of the theorem.

### T3 (CRASH; upstream: yes). A parametrised instance of a module that passes a defined operator as an argument stops tlapm

`c/MO.tla`: `Q(z) == z = c`, `T(F(_)) == F(1)`, `U == T(Q)`. `c/D5.tla`: `G(a) == INSTANCE MO WITH c <- a`, `THEOREM G(1)!U ...`.
`Failure("Expr.Levels: ARITY")` with both parsers, upstream the same [RUN]. Cause [READ]: `resub_for` replaces the argument `Q` by `Q(a)`, a partial application; it should be `LAMBDA z : Q(a, z)`.

### T4 (COMPLETENESS and DOC). The rules refuse an instantiated WF whose action parameter gets an action, with a message that is no longer true

`d/E4S.tla`, with `SpecP(p) == Init /\ [][Next \/ p]_vars /\ WF_vars(A(0) /\ p)` in `MI`:

    Inner(q) == INSTANCE MI
    THEOREM Inner(y)!SpecP(v' = v) => \EE q : Inner(q)!SpecP(v' = v) BY EEIntro

Valid; refused with both parsers: "an ENABLED formula of an instantiated module contains a prime that the ENABLED does not bind" [RUN]. With `DEF Inner!SpecP` added it is accepted, with both parsers (`d/R2.tla` E4) [RUN].
Since 81faec0b the form means `\E v : ENABLED B`, so the prime is bound; `slevel_enabled_lambda` (e_tquant.ml:763) refuses a body of level 2.
`TLAPS.tla` line 574 says that no such prime is left "for every INSTANCE that SANY accepts"; E4S is accepted by SANY.
The refusal is on the safe side. Fix: return level 1 for a body of level at most 2 (the meaning is ENABLED of the body), or at least name the way around (cite the definition) in the message; correct the sentence in `TLAPS.tla`.

## 2. What held

### 2.1 Time flags and constancy marks after INSTANCE

**The depth-1 argument** (`localize_axioms` marks the instantiated assumption `Always` without a closure test). I agree with it [ARG]: let T be `ASSUME Ax, H PROVE L`. T is valid for all values of the parameters, so its instance is valid when read literally.
Boxing Ax weakens T, so the boxed T is valid too. Two valid formulas have the same value in any context, so no position of T (hypothesis of a hypothesis, goal, negated) can tell them apart.
The argument needs exactly one thing, that the literal instance is valid. T1 is the one way I found to violate that, and it does not involve the flag.
One level further the flag does not survive: `unset_time` runs on every theorem that goes through `localize`, including the assumptions added by the inner instance [READ].

**Producers of a flag** [READ], all that `grep` finds:

| Producer | Verdict |
|---|---|
| `E_anon#hyp` (NotSet to `compute_time`) | right if the constancy marks in the context are |
| `M_elab.localize` | `unset_time` on the whole theorem; the parser allows a sequent only as a theorem, a step or a hypothesis, so the cases Definition and Axiom, which do not call it, contain no flag that PTL reads |
| `M_elab.localize_axioms` | above |
| `M_t.hyps_of_modunit`, `M_gen.generate` | theorems, axioms (checked to be constant), module-level USE: valid formulas |
| `P_gen.cited_time` | `I!Ax` has the provenance `Proof Always` but no fact after it, so in a Now scope its body is classified |
| `P_gen.prove_assertion`, `use_assertion`, `Use` | the time of the scope, `Now` as soon as a hypothesis is not `Always` |
| `P_simplify` HAVE, CASE, PICK, TAKE, WITNESS | `compute_time`, or a bounded declaration, which makes the scope `Now` |
| `Pltl.expand_domains` | `compute_time` of `c \in S` |
| `m_elab.ml` 1089-1107, 1381-1397, `p_visit.ml` `bump` | contexts of the ENABLEDrules check and of visitors; not sent to PTL |

**Producers of a constancy mark**: `const_visitor` recomputes every node; the only shortcut (`has_const` on a hypothesis or a definition) is never set on a node that survives [READ]. `Opaque` counts as constant, and the names `$EnabledWrapper` and `$CdotWrapper` are Opaque:
the application is constant only if its body is, and a prime that is left makes the body non-constant, so this is right for the new forms [READ, ARG].

**Battery** (`gen/gen.py`, `go.sh`, `cmp.py`) [RUN]. A constant module with random valid theorems with nested ASSUME (depth 2 to 4), and claims `BY I!L, PTL` in which random hypotheses and the conclusion are boxed;
the validity of each claim is decided by enumeration of all lassos of length at most 3 over two propositions. A claim counts as proved only if all its obligations are.

| Set | Parser | Modules | Invalid claims proved | Valid claims proved | "Before" (run-audit2), invalid proved |
|---|---|---|---|---|---|
| direct citation; named, unnamed, two levels, instance of a module that EXTENDS an instance, EXTENDS of an instantiating module, `c <- IF ...`; with and without definitions and an ASSUME (15 routes, 2 seeds) | default | 30 | 0 / 4428 | 1623 / 1623 | 84 on 9 of these modules |
| the same inside 8 proof structures: SUFFICES, HAVE, CASE, `USE I!L`, a step then PTL, `[]I!L`, a Now scope opened by PICK, a negated goal (10 routes) | default | 10 | 0 / 1118 | 405 / 405 | 38 / 451 on 4 of these modules |
| direct citation (4 routes) | SANY | 4 | 0 / 440 | 168 / 168 | 11 / 107 on 1 of these modules |

SANY refuses HAVE and CASE for a temporal goal, so the proof structures ran with the default parser only.

The columns "before" show that the battery finds the old hole; on the current tree no invalid claim is proved, and every valid claim is.

**By hand** [RUN], no false statement proved:
- `b/UL` (both parsers): labels on nested hypotheses, nested `NEW k \in {c}`, `NEW k, k = c`, operators and LAMBDAs as arguments. Before: 5 of the 8 claims proved, one of them valid; now only the valid one.
- `b/S2`: `I!Ax`, `I!L`, `USE I!L` cited in a Now scope, then PTL. `b/N1`: `I!L` as hypothesis of a hypothesis, at depth 3, as goal, negated. The false claims fail and the true ones pass.
- `c/D1`: INSTANCE in DEFINE and in LET, plain and parametrised: `I!P' = I!P` (hidden and expanded; so the stale level that would be the twin of F2 does not exist), `[]` of `I!S` (LET), `I!T(LAMBDA ...)`, set, CHOOSE.
- `c/D2`: assumptions on NEW STATE / ACTION / TEMPORAL / CONSTANT, `NEW j \in {x}`, PICK, TAKE, WITNESS, HAVE, then PTL.
- `b/S1b` (SANY only; the default parser does not let a submodule see the outer declarations): a submodule that cites an instance theorem of the outer module still gets the assumption of the instantiated module.
- `a/KU1`-`KU15`, `KU17`: a theorem that is not constant hidden behind LET, second-order operators, CHOOSE, NEW, UNCHANGED, ENABLED: the module is not taken for a constant module and the instance is refused.
  `a/KW1`-`KW3`, `KW5`-`KW7`: a state function hidden in LET, definitions of an instance: refused for a constant of a module that is not constant.

### 2.2 AAElim with `B => \AA x : F`

Correct [READ, ARG]: `split_goal` returns every antecedent, each must be `has_avail` (TRUE, a conjunct of a visible fact, or an antecedent of the reading of the goal that is used), and all of it is about the current behavior.
`find_witness`, `param_free` and `check_wf` get the formula `\AA x : F` that comes from the split, and the freshness condition is on that formula; the variable may occur in B, which is harmless because B is only evaluated at the current behavior.
[RUN] `d/AAE.tla` (default parser): 4 valid uses accepted; 17 invalid or not derivable ones refused: B missing, `[]B`, `<>B`, `B'`, `B \/ B2`, one of two conjuncts, a boxed implication, the converse, the negation, B with another constant, `(F(v) => B) => F(v)`,
a quantified variable of another kind, the variable x of F as instance, the same variable twice, a nested ASSUME, a STATE parameter as antecedent; and boxing the result of an AAElim step in a Now scope with PTL. SANY rejects this file (levels of `B'`), so this set ran with the default parser only.

### 2.3 The rules on instantiated ENABLED

[READ] `occurs`, `tops`, `lower`, `safepos` go through `parts`, which enters the LAMBDA of a form, so a variable or h' inside a form is seen. `safepos` is false under any Opaque head. A \cdot form (the body is now a pair) is refused by its head, whatever is in it.
`slevel_enabled_lambda` refuses a body with a prime that is left. `Prep.normalize_wrappers` runs before the rules and rewrites visible forms with ENABLED itself; hidden definitions keep the form and are refused as in T4.
[RUN] `d/R1`, `d/R2`, `d/R3` with `Inner(q) == INSTANCE MI`, WF and SF with a parameter in the action: accepted, and valid: EEIntro of `Inner(q)!Spec`, `SFair(1)`, `EnC(v)`, `SpecP(v = 1)`; EEElim of `Inner(q)!Spec`; EEHistory with `ENABLED A(0)` of an instance in g, or with the subscript `Inner(h)!vars`; EEPace with an instantiated ENABLED as v.
Refused: the witness hidden in an argument (`Inner(q)!EnP(y)`, `SpecP(y' = 1)`), h or h' passed to a parameter under ENABLED or under a prime of the instance, h as the instance parameter, `Init'` of `Inner(h)`, h' behind LET, a LET INSTANCE with h in EEHistory, the prediction inside a form in EEProphecy,
actions under [] through an identity operator.
Two uses that I expected to be refused are accepted and are valid, because the bound variable disappears after unfolding (`W1`, `H6` in `R1`).
`d/NV`: `Inner(y)!EnP(q) <=> (q = 1)` for a NEW VARIABLE and a NEW STATE q is not proved, with and without ExpandENABLED; for a NEW CONSTANT it is proved, and valid.
I did not derive FALSE from EEClock, EEPace or EEHistory together with a flag or a form; T1 gives FALSE without them.

## 3. Not covered

- The suites, and the rest of the ENABLED fix (`e_action.ml` beyond the parts that the rules and the constancy marks use): I read the forms and `normalize_wrappers`, not the two rewriting passes.
- Battery: only two propositions, state-level atoms, lassos of length at most 3 (a claim that fails only on longer ones would be counted as valid; none was needed), PTL only, no temporal operators inside the instantiated module (they would make it non-constant), no NEW declarations in the nested sequents.
- SANY for the hand modules `S2`, `N1`, `D1`, `D2`, `AAE`, `R1`, `R3`: SANY or the conversion of its output stops on a line of each (a cited ASSUME of an instance, a definition of an instance in DEFINE, `NEW STATE j \in S`, levels), so these ran with the default parser only. `UL`, `NV`, `R2`, `E4S`, `S1b` and the modules of T1 to T3 ran with both.
- `RECURSIVE` operators: rejected by tlapm in the two shapes I tried (`f/RC1`, `RC2`), so their treatment in `e_substitutive.ml` (unknown heads count as substitutive) was not reached.
- Fingerprints, the LSP server, line ranges; back-ends that are not installed.
