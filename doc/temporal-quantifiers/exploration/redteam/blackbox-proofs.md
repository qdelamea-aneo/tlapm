# Red team, lens 4: black-box exploitation through realistic proofs

Tree 9787252b, binary run-audit. Modules, scripts and logs: `/home/user/ee-work/redteam/blackbox-proofs/`
(`./run.sh Mod` = `tlapm --cleanfp --toolbox 0 0 Mod.tla` + summary, logs in `out/`; `./runs.sh Mod` adds `--parser sany`).

**Result: no false theorem was proved and no rule step was accepted wrongly.** 158 theorem statements in 31 modules (mostly
false targets, plus valid controls and completeness probes). A script checked every THEOREM block: the 11 that are fully proved are
valid, or (A01 T2) rest on an OMITTED lemma that I do not claim valid and are not counted.
This is evidence from a finite set of attacks, not a proof of soundness.

## 1. Findings

No SOUNDNESS or UNJUSTIFIED finding.

### F1 (CRASH, pre-existing in upstream, not a rule defect)
`INSTANCE` of a module containing an operator with a parameter under ENABLED aborts tlapm before any obligation:
`En(q) == ENABLED (u' = q')`, then `I == INSTANCE M7 WITH u <- y`. Output: "Declared operator `q` has unknown level and occurs within the
scope of ENABLED ...", then `Assertion failed` at `src/expr/e_action.ml:368`; exit code 3 on the audit binary. Reproduced with the unmodified
binary: `cd up; /home/user/ee-work/run-main/tlapm --cleanfp D0.tla`. Relevant here because an inner specification with a hidden variable is
naturally written `Spec(q) == ...`.

### Completeness (`V01.tla`, all statements valid, all refused)
- C1 `P => ((\EE h : H(h)) => G)`: EEElim sees only one implication level ("there is no usable fact ... \EE x : F").
  Workaround: `P /\ (\EE h : H(h)) => G`, or an ASSUME step.
- C2 `~(\EE h : H(h))` from `ASSUME NEW VARIABLE h PROVE ~H(h)`: refused; must be rewritten as `(\EE h : H(h)) => FALSE`.
- C3 `(\EE h : F(h)) /\ (\EE k : G(k)) => R` from one lemma with two NEW VARIABLEs: refused (one quantifier at a time).
- C4 `\EE h : h = y /\ [][h' = y']_<<h, y>>`: EEHistory insists on the conjunct `v' # v` (R1 says it is not needed).

## 2. False targets and where each attempt stopped

| Module | False target (counter-model) | Where it stopped |
|---|---|---|
| B01 | `(\EE x : [](x=0)) => [](v=0)`; `F(v) => \AA x : F(x)` (v=1 forever) | EEElim "conclusion mentions its variables", also with the eigenvariable named v; AAIntro hypothesis not a side hypothesis; SMT/Isa/PTL do not identify the new v with the module's v through a hidden definition |
| B02 | `(\EE:F)/\(\EE:G) => \EE:F/\G`, F=[](x=0), G=[](x=1) (any behaviour) | two eliminations both named h: PTL refuses F(h) for the second h; EEIntro: conjunct missing |
| B03 | hidden x forces `y' # y` infinitely often (y constant); clock on a real variable, or with y in a subscript | action step `[t'=~t]_t => ... y' # y`; EEClock shape |
| B04 | history variable with guard `h < 3` (x=0,1,2,3,4); 7 malformed histories | first-order step `[NextH]`; EEHistory shape, subscript, SafePos |
| B05 | history adds WF; clock used to derive `[]<><<Next>>_x` (x=0 forever) | PTL; `<<t'=~t>>_t => <<Next>>_x` |
| B06 | prophecy with possibly empty Pi (S={}), no premise, unboxed premise, `p'=p`, one p for two conditions (x: 0,1 with x'=p and x=p), unguarded use of guarded premise, `[]<>(x=p)` | EEProphecy: missing premise / shape; last one: PTL |
| B07 | not machine closed: S = 0 then +1 steps, L contains `<>[](y=0)`, cut formulation (x=0,1,1.., cut after x=1) | rule steps all legitimate and accepted; the step `h'=0` satisfies `[h'=h+1]_h` fails. Three further PTL steps also fail, some for lack of help, not falsity |
| B08 | `[]\EE x:F => \EE x:[]F`, F = x=y /\ [][FALSE]_x (y changes); duals | PTL, SMT, Isa, Zenon all fail; EEElim goal mismatch |
| C01 | `\EE x : []~ENABLED(x' # y')` from `~ENABLED(y' # y')` (every behaviour) | EEIntro: y occurs in the formula; `[](h=y)` does not let any backend, ExpandENABLED or ENABLEDrules rewrite under ENABLED |
| C02, H01 | WF of the hidden variable with witness y. H01: A(q) = q'=1-q /\ y'=y, y=0 forever: `Live(y)` is vacuous, `Live(x)` false | `ENABLED<<A(h)>>_h <=> ENABLED<<A(y)>>_y` not proved by any backend; `I(y)!Live` (INSTANCE) and `Live(y)` (operator) are kept apart, and `I(y)!Live` is correctly refuted |
| C03, E07 | `y' # y`-type assumptions via HAVE, CASE, PICK, NEW c \in {y'}, action-level conclusion (K: h=0 /\ [][h'=1 /\ (h=0 => y'=y)]; \EE h:K is valid) | EEElim: named the action assumption, domain or goal every time |
| C04, G01 | `y=0 => [](y=0)` through eigenvariables, EEElim results, hidden definitions of `\EE`, INSTANCE operators, bounded constants (y=0,1,..) | PTL: Now facts are never boxed |
| C05 | `\A c \EE => \EE \A c`; rigid constant from state (`y` changing in Nat) | SMT/Isa/PTL; PTL |
| C06 | circular use of a step/theorem name; assumption re-derived by SUFFICES | citing its own name gives only its assumptions; SUFFICES obligations fail |
| D01, F02 | valid `NEW VARIABLE` lemma under ENABLED used at y,y, at a repeated variable, at a STATE parameter, or through INSTANCE | ENABLED stays lambdified; no backend instantiates; valid instances with distinct variables are proved |
| D02 | `(h=y)'` from `[](h=y)` used to kill `ENABLED(h'=0 /\ y'=1)` (would give FALSE) | ENABLEDrules: "assumptions of level > 1"; ExpandENABLED fails |
| E01-E03 | PICK / WITNESS / TAKE for `\EE`, `\AA`; `\A c : \EE x : [](x=c)` at c := y | user error or unproved; `\EE` atoms keep constants and variables apart |
| E04 | swapped bound variables, witness of level 2, `\EE x : [](x' = y)` | EEIntro / EEElim refusals (order, level, not well formed) |
| E05 | Spec1 => \EE q : Hi(q), Hi with WF of a joint step (x=0 forever) | the step linking t to x' fails |
| E06 | theorem of an instance whose ASSUME is false (C <- 1) | fact carries the hypothesis `1 = 0`; EEElim rejects it |
| F03 | second non-machine-closed pair; `\AA b` from one cut b | PTL (needs c named as another variable) |

SANY: 27 modules (A01, H01, H02, V01 not run) were run; 16 load and give the same counts as the default parser (B03, B07, E05 before a
small later extension). The other 11 are rejected as whole modules (name reuse, level errors, HAVE/WITNESS on a temporal goal, instance arity).

## 3. Reading done, and what was checked by argument
Read `e_tquant.ml` up to the entry points, the tag and time flags in `p_gen.ml`, `coalesce.ml`, `pltl.ml`, `box_closure`, and the level check of ENABLEDrules.
I looked for, and did not find, a counterexample to: side hypotheses proved at action level (they hold at the transported behaviour by INV);
extra unused conjuncts in EEElim (D3); body `P => Q` in EEIntro/AAIntro (D4); guarded prophecy when no guarded step follows; subscripts `<<h, <<>>>>`.

## 4. Most instructive failed attacks
H01 (WF capture, operator versus INSTANCE), D02 (ENABLED under `[](h = y)`), B07 (non-machine-closed cut), G01 (time flags of `\EE` facts), F02 (lemma instances).

## 5. Not covered
- Fingerprint reuse between runs (always `--cleanfp`); Toolbox line ranges; module-level USE of a rule pragma.
- Full refinement proofs with prophecy and history combined; second-order operators; RECURSIVE.
- Theorems of parametrised instances: in F01 the instance body is mis-indexed (issue #385, out of scope), so these attacks say little.
- Several failing leaves are timeouts at default limits; a longer timeout was not tried.
