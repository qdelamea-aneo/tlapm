# Lens 3: provenance tag, context cleanliness, proof structure, wiring

Audited: `/home/user/wt/audit` (9787252b), binary `run-audit`, compared with `run-main`. Modules: `/home/user/ee-work/redteam/tag-context-wiring/`.
Runner: `./run.sh File.tla [options]`, i.e. `tlapm --cleanfp --cache-dir <scratch> [options] File.tla`.
[RUN] = observed, [READ] = from the code, [ARG] = hand argument.

## Result

- No false theorem was obtained through a wrong RULE step. No assumption was hidden from CleanCtx, and no unproved sequent was accepted as S.
- Two false theorems are proved with every obligation green, in both parsers, because of one line next to the tag in `p_gen.ml:gen_step`
  (the TIME given to a cited fact). Both are also proved by the unmodified upstream binary. The wrong step is a PTL step, not a rule step.
- The suppression marker `(*{_}*)` makes a rule step "proved" without calling the checker, also under `--strict` (upstream feature).

## Findings

### F1 (SOUNDNESS, pre-existing upstream, not a rule step): a theorem cited inside its own proof is recorded as holding at all times

File `S01_self_cite.tla`:

    A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)
    THEOREM T == A \/ []~A
    <1>1. ~A
      <2>1. SUFFICES ASSUME A PROVE FALSE  OBVIOUS
      <2> QED BY <2>1, T, PTL DEF A
    <1> QED BY <1>1, PTL

Command: `run-audit/tlapm --cleanfp --toolbox 0 0 S01_self_cite.tla` (same with `--parser sany`).
Observed [RUN, repeated]: `[INFO]: All 8 obligations proved.` in all four combinations {audit, main} x {tlapm, sany}.

Counter-model: y = 1, then (0, 1) forever, i.e. the lasso 1 (0 1)^w. At position 0, y # 0, so A is false. At position 1, y = 0 and both
[]<> conjuncts hold, so A is true and []~A is false at position 0. Hence T is false at position 0.

Cause: `p_gen.ml:gen_step`, case `Use`: `tm` is read from `Defn (_, Proof tm, _, _)`. Inside the proof of T, `m_gen.ml:generate` has put
`Defn (Operator (T, ..), Proof Always)` in the context, but no Fact T. The support obligation for the cited T is proved from the
assumption A of <2>1 (scope Now; A => T is trivial), and the resulting fact is nevertheless recorded as `Always`. PTL then uses []T under A,
which contradicts A, so ~A is "proved" and boxed.

Relation to the tag: the `derived` tag on that fact is correct (it holds at any behavior satisfying the untagged facts), and the checker
ignores time. INV is not violated. The error is in the time, which every PTL step around a rule depends on.

### F2 (SOUNDNESS, pre-existing upstream, not a rule step): same line, reached through the ASSUME of an instantiated constant module

`KA.tla`: `CONSTANT c   ASSUME CA == c = 0`. `I07_axiom_time_unnamed.tla`:

    VARIABLE y
    INSTANCE KA WITH c <- y
    THEOREM ASSUME y = 0 PROVE [](y = 0)
    BY CA, PTL

Observed [RUN, repeated]: `All 3 obligations proved` for {audit, main} x {tlapm, sany}. Counter-model: y = 0, then 1 forever.
Legal TLA+: KA is a constant module, so SANY accepts a state-level substitution (this differs from #213, where SANY rejects the INSTANCE).

Cause: `m_elab.ml:localize_axioms` replaces the axiom by `Definition (.., Proof Always, ..)` without a fact. `BY CA` creates the support
obligation y = 0, proved from the Now assumption; `gen_step Use` then takes `Always` from the Defn.
Named instance (`M!CA`): proved with the default parser (`I04`, `I05`, `I06`); `--parser sany` aborts (F5).

Suggested fix for F1 and F2 [ARG, not tested]: in `gen_step Use`, trust the time of `Defn (_, Proof tm, ..)` only when the context really contains the
corresponding `Fact (Ix 1, _, tm)` just after the Defn (steps, aliases, finished theorems); otherwise use `time_flag`. Independently,
`localize_axioms` could give these definitions the kind `User`. Add both modules as soundness tests.

### F3 (UNJUSTIFIED, upstream feature, partly declared as W3): `(*{_}*)` suppresses the rule obligation

`X03_supp_rule.tla`: `<1>1. y' = y  (*{_}*) BY EEElim` then `<1> QED BY <1>1`.
Observed: `All 2 obligations proved`, exit 0, also with `--strict`. The checker is never called, and the step becomes a derived fact.
Counter-model: any behavior whose first step changes y. Default parser only (for SANY the marker is a comment, and the obligation is generated and fails:
`X02_supp.tla`). Upstream does the same for `(*{_}*) OBVIOUS`. Cause: `p_gen.ml:collect` drops obligations of proofs with `Props.supp`;
they are counted in `sum_suppressed`, which neither the final message nor `--strict` looks at.
Suggested: refuse the marker on a proof that uses a `Tquant` pragma, or let `--strict` fail when `sum_suppressed` is not 0.

### F4 (COMPLETENESS): a lemma of an instantiated module that has an ASSUME can never be the fact S

`I11_inst_direct.tla` (second theorem), `I08_chain.tla`: `localize_axioms` puts the assumption in FRONT of the lemma's own hypotheses:
`ASSUME k = 0, NEW VARIABLE x, [](x = k) PROVE ..`. `e_tquant.ml:sequent_fact` wants the variables first and answers "it does not start with
NEW VARIABLE declarations", even though k = 0 is a usable fact. Workaround: restate the lemma as a step.
Suggested: accept Facts before the `Flex` declarations as (x-free) side hypotheses.

### F5 (CRASH, upstream)
- `BY M!CA` (assumption of a named instance) with `--parser sany`: uncaught `Sany.Conversion_failure`, "Invalid definition reference in BY proof" (`I06`).
- `P(q) == INSTANCE MZ` where MZ instantiates a module with an ASSUME: `Module.hyps_of_modunit: naxs > #cx`, assertion failure (`C01_param_chain.tla`).
  `m_elab.ml:localize` keeps `naxs` although the sequent has become a LAMBDA with an empty context.
- `PICK <<c, d>> \in S` / `TAKE <<c, d>> \in S`: "use instead the class P_visit.map_concrete" (`T01`, `T02`). Consequence: the attack through
  `FreshTuply` could not be run. [READ] `check_assumptions` looks only at the domains of `Fresh`, not `FreshTuply`; if tuple steps ever reach
  the checker untranslated, the domain `{<<y', 0>>}` would escape CleanCtx. Refuse on `FreshTuply` there.

### F6 (DOC)
- `-C`: a module with rule steps ends with "Proof checking done. No errors found." although Isabelle saw neither the rule steps nor the PTL/SMT steps
  (`W06.tla`; the .thy file has no lemma). Same as upstream for PTL and SMT; the documentation block in TLAPS.tla should say so for the rules.
- After a WITNESS with a non-constant term the refusal prints "its conclusion F is not the body F" with two identical formulas, because the
  `Unprimable` mark is not printed (`Z01_witness.tla`).
- An internal timeout in the checker is reported as "internal error (Tlapm_lib__Util.Internal_timeout)" (`U01_blowup.tla`): `check` catches the exception. It is a refusal, hence sound.

## Attacks that held

| Attack | Files | Outcome |
|---|---|---|
| action formula in the domain of PICK (single, several bounds with ditto), NEW CONSTANT, NEW STATE | T04, T05, P01, P02 | domain refused |
| assumption hidden in nested ASSUME (constant, double, bounded domain), in a label, CHOOSE, `= TRUE`, `~[A]_0` | P03-P09 | refused |
| re-derived action fact + nested SUFFICES + BY ONLY; CASE on a DEFINEd operator, then HIDE DEF | N01, N04 | original assumption found |
| action formula as goal antecedent, or in a goal `A => (B => C)`; ACTION / TEMPORAL parameters | N02, N03 | refused |
| Now \EE assumption through definition, INSTANCE, operator argument, DEFINE, HAVE, CASE, SUFFICES, then boxed by PTL | Y01 | 7/7 false theorems fail at the PTL step |
| WITNESS of a variable under [] or \EE, visible and hidden definition | Z01, Z02 | refused |
| instance lemma whose module has ASSUME: is the ASSUME dropped or turned into a fact? chain of INSTANCE, EXTENDS + INSTANCE | I03, I08, I09, I11 | kept as hypothesis of the lemma; must be proved |
| parametrised INSTANCE, lemma cited as `P(y)!S1` and `P!S1` | I10 | support obligation fails (wrong indices are #385) |
| pragma + Trivial / EEIntro / ENABLEDaxioms / SMTT+AutoUSE; BY ONLY; `BY DEF EEElim`; USE in a proof | W04 | 10/10 false theorems fail |
| own `EEElim == TRUE` without pragma, own pragmas with body FALSE or a parameter, own "trivial" pragma, no EXTENDS TLAPS | W03 | false theorems fail in both parsers |
| options: --method (smt, fail; eeelim and trivial are rejected as unknown), --stretch 0, --nofp, --safefp, --noflatten, --nonormal, --threads 1, -k, --strict, --wait 0, --printallobs, --fpp, --toolbox ranges, -C | W05 | false rule step never proved |
| old fingerprint file present, `--usefp` | W05 | rule obligations `already:false`, refusal repeated |
| exponential definitions (2^30) in an assumption | U01 | refused after the internal timeout (5 s) |

Default parser only, known (#213): `INSTANCE M WITH c <- y` where M has a primed theorem about the CONSTANT c (I01, also upstream).
I02 is the same problem with a CONSTANT operator (`P(0) => [](P(0))` is valid for a constant P only); SANY rejects both INSTANCEs.

## Why the tag holds [READ]

- The tag is set at the listed sites only; hypotheses from `prove_assertion` are never tagged; no pass removes a `Fact` (Forget and Hide change visibility only).
- HAVE, CASE, TAKE, PICK all become Assert/Suffices, so their formulas are untagged Facts or `Fresh .. Bounded`, which `check_assumptions` inspects, hidden or not.
- `find_meth` gives `[Tquant r]` as the only method of an `Ob_main` obligation, and `trivial` never applies to `Ob_main`. A refusal therefore cannot be followed by another backend.
- `Method.Tquant` maps to `Fail` in the fingerprint file, which `fp_writes` filters.
- Instance axioms stay in the sequent of the instantiated theorem in `m_gen.generate`; `hyps_of_modunit` does drop them, but only in the contexts used for elaboration.

## Not covered

LSP server; the statements of the rules themselves and unfolding (lenses 1 and 2); RECURSIVE operators in instances; `--isaprove` (deprecated, no effect);
tuple declarations that reach the checker; hand-forged fingerprint files; `Submod` theorems with rules; the fix proposed for F1/F2 was not built.
