# Red team, round 2, lens 1 — the relaxations added after round 1 and the rule EEPace

Audited tree: `/home/user/wt/audit2` (commit 7251840d), binary `/home/user/ee-work/run-audit2/tlapm`; upstream binary `/home/user/ee-work/run-main/tlapm`.
Scratch: `/home/user/ee-work/redteam2/relaxations-pace/` (modules, `r.sh`).
Command used everywhere: `cd /home/user/ee-work/redteam2/relaxations-pace && /home/user/ee-work/run-audit2/tlapm --cleanfp --toolbox 0 0 [--parser sany] <File>.tla` (wrapped by `./r.sh File.tla [default|sany|main|mainsany]`, which prints the final status of every obligation that is not proved by a backend).
Tags: [RUN] observed with the audit2 binary; [READ] from `src/expr/e_tquant.ml` (line numbers of commit 7251840d); [ARG] hand argument.

## 0. Result

No false theorem is proved, and I found no accepted shape without a soundness argument. I read all of `e_tquant.ml` outside the unit tests (lines 1–2490), the wiring in `prep.ml`, `p_gen.ml`, `m_t.ml`, `m_gen.ml`, `m_elab.ml` (`localize_axioms`, `instantiate`), then ran 96 attack theorems (false, or not of a documented shape) in 15 modules and 41 valid probes in 7 modules. Every attack keeps at least one failed obligation, for the reason the code predicts. With `--parser sany` the modules that SANY loads give the same verdicts (A4, A5, A6, C1, C3, D1, D2s, D3, K1, K2, K3, K4 were compared); SANY rejects C2 (theorem L3 has an action as the antecedent of a temporal formula), D2 (an ASSUME/PROVE name used as a formula) and X1 (the INSTANCE).

What I report: four completeness gaps (one of them upstream), three documentation mismatches. No SOUNDNESS, no UNJUSTIFIED, no CRASH that is new on the branch.

## 1. Findings

### C1 — COMPLETENESS — AAElim does not read a usable fact `B => \AA x : F`

- File `K4.tla`, theorem `A1`: `LEMMA AllP == Spec => \AA b : P(b)`, then `THEOREM Spec => P(v)  BY AllP, AAElim`.
- Observed [RUN, both parsers]: `The rule AAElim does not apply: there is no usable fact of the form \AA x : F`.
- Why it matters: EEElim reads `B => \EE x : F` with B available (`rule_eee`, lines 1739–1745) and the first form of EEIntro closes the facts under modus ponens (`close_mp`). `rule_aae` (lines 1859–1863) only takes a fact whose head is `Tquant (Forall, ..)`. An invariant-style fact `Spec => \AA b : ...` is the natural form.
- Way around [RUN, `K4.tla` `A2`]: `<1>1. (\AA b : P(b)) => P(v) BY AAElim`, then `BY <1>1, AllP, PTL`.
- Suggested fix: in `attempt`, collect the candidates as `rule_eee` does (`split_goal a` with all antecedents available). Sound for the same reason: the instance is needed at the current behavior only.

### C2 — COMPLETENESS — side and leading hypotheses of the fact S must be literally usable; a usable implication does not provide them

- File `K4.tla`, theorem `B1`: goal `Spec => ((\EE h : Q(h)) => G)`, lemma `ASSUME NEW VARIABLE h PROVE Spec /\ Inv /\ Q(h) => G`, cited fact `SpecInv == Spec => Inv`.
- Observed [RUN, both parsers]: EEElim refuses, `the hypothesis [](y = 0) of the fact is neither a conjunct of the body ... nor a usable fact (or goal antecedent)`.
- Way around [RUN, `B2`]: prove `Spec /\ Inv => ((\EE h : Q(h)) => G)` with EEElim, then PTL.
- `close_mp` is deliberately limited to the first form of EEIntro (comment at line 1169: the other rules need the facts at another behavior). For EEElim / AAIntro the conclusion of a usable implication whose antecedents are goal antecedents (checked SI) or usable facts also holds at the transported behavior, by the argument already used for side hypotheses, so the restriction costs a step in every refinement proof that has an invariant.

### C3 — COMPLETENESS (UPSTREAM, same with run-main) — a lemma whose leading hypothesis is a DEFINED boxed formula cannot be proved with PTL from step facts

- File `K2.tla`: `<1>1. ASSUME Spec, NEW VARIABLE h PROVE Q(h) => [](h = 0)` with `<2>1. x = 0 /\ h = x => h = 0` and `<2> QED BY <1>1, <2>1, PTL DEF Spec, Q` fails (`ls4 false`); the same step with `[](x = 0)` written out (`<1>2`) is proved. Identical with `run-main` [RUN].
- Cause: `Expr.Temporal_props.compute_time` does not look through the definition `Spec`, the scope becomes `Now`, and `<2>1` is not boxed.
- It is reported here because the relaxation (a) invites exactly this form (`ASSUME Spec, NEW VARIABLE h, ... PROVE ...`): the leading hypothesis has to be written out, or left in the conclusion (`PROVE Spec /\ ... => ...`), for the lemma to be provable.

### C4 — COMPLETENESS / DOC (default parser only) — a state-level nested ASSUME with NEW VARIABLE is refused by CleanCtx at top level and accepted under a conjunction

- File `D2.tla`: with `LEMMA Seq1 == ASSUME NEW VARIABLE z PROVE z = z`, theorem `N2` (`ASSUME Seq1, \EE h : ... PROVE ...`, EEElim) is refused: `a nested ASSUME declares the variable z`; theorem `N1`, which differs only by the assumption `Seq1 /\ TRUE`, has its EEElim step accepted (`proved`, prover `eeelim`; the theorem itself keeps a failing PTL step in the proof of its lemma, which is beside the point) [RUN]. SANY rejects both (`ASSUME/PROVE used where an expression is required`).
- Cause [READ]: `si` (lines 836–894) applies the strict `Sequent` clause only to a sequent at the top or under a connective of a formula of level 3; any formula of strict level <= 1 is accepted by the first clause (line 864), and `slevel` gives a sequent the maximum of the levels of its parts (line 738).
- Not a hole [ARG]: a sequent all of whose parts have level <= 1 is evaluated at the first state of the behavior and of its variants (for all values of z: A(z) => B(z) in the first state), so it is a state predicate and invariant under stuttering; a `NEW ACTION` / `NEW TEMPORAL` parameter that is used raises the level and the strict clause applies. The inconsistency is that the top-level clause is stricter than the comment's reason requires, and the comment ("a nested ASSUME / PROVE may only declare constants") does not describe what the function does.
- Suggested fix: in the `Sequent` clause, accept the sequent when `slevel` of the whole sequent is <= 1, or say in the comment that the clause is only reached for temporal sequents and top-level ones.

### D1 — DOC — the subscripts of EEPace / EEHistory / EEProphecy accept the bound variable at any position

`TLAPS.tla` says "The subscript may be <<v, t>>, or <<t, v1, ..., vn>>". `subscript_candidates` (lines 1935–1950) partitions the tuple, so `<<x, t, y>>` is accepted too: `D2s.tla` `S1` (EEPace) and `S2` (EEHistory) are proved, All 4 obligations [RUN, both parsers]. Valid (the tuple is unchanged iff its components are); the text is narrower than the code.

### D2 — DOC — the first form of EEIntro also fires implications that are ANTECEDENTS of the goal

`TLAPS.tla`: "The conclusion of a usable implication counts as a usable fact here". `close_mp` is applied to `available v ants`, which contains the goal antecedents: `([](x = 0) => [](v = x)) /\ [](x = 0) => \EE h : [](h = x)` and its curried form are proved by `BY EEIntro` with no fact (`D3.tla` `M1`, `M2`) [RUN, both parsers]. Valid (the antecedents are assumed of the current behavior); `M3`, where the antecedent of the implication is missing, is refused.

### D3 — DOC — AAElim: the asymmetry of C1 is not documented

The EEElim paragraph says "(or B => \EE x : F with the conjuncts of B usable)"; the AAElim paragraph says only "A usable fact \AA x : F", and the conventions do not say that the implication form is specific to EEElim. If C1 is not fixed, state it with the way around.

## 2. What held

For each item of the lens: what the code does [READ], why it is sound [ARG], and the attacks [RUN]. "Refused" means: the rule step is the failing obligation, with the reason quoted.

### (a) Leading hypotheses of the fact S

[READ] `sequent_fact` (1292–1360): leading `Fact`s (each lowered out of the facts before it), then at least one `Flex`, then only `Fact`s; a hypothesis after the variables is lowered out of the facts before it (`lower l`) and then out of the j leading slots under the k variables (`lower_under k j`, with `occurs_range k (k+j)` as guard). Anything else before or between is an error (`Fresh` before the variables: the "declares n before the declaration of its variables" message). `missing_lead` requires every conjunct of every leading hypothesis to be available (`has_avail`: `TRUE` or `eq` to a conjunct of a VISIBLE fact or to a goal antecedent). Used by `rule_eee`, `rule_aai`, `rule_eei_eq` and nowhere else.

[ARG] S at a behavior t says: P(t) implies H => C for all x-variants. P cannot mention x. EEIntro-eq uses S at the current behavior, where an available fact holds. EEElim / AAIntro use it at the transported behavior tau: an available fact is an untagged usable fact (SI by `clean_ctx`), a tagged one (INV), or a goal antecedent (SI checked, lines 1795–1798 and 1844–1847).

[RUN]
- Index arithmetic, `A5.tla`: two leading hypotheses, two variables, two hypotheses after them, four context variables. The valid theorem `V` is completely proved; `F1`–`F4`, each false and differing from `V` by one variable (leading hypothesis about another variable, available fact about a neighbour, body of the quantifier with the variables swapped, side hypothesis about a neighbour), are refused with messages that name the right variable. Same with SANY (4/31 failed).
- Hidden fact, `C2.tla` `L1`: the leading hypothesis is the statement of a named step that is not cited: refused ("is not a usable fact"). Action as goal antecedent in AAIntro, `L3`: refused ("the goal antecedent x' # x is not invariant under stuttering"). State predicate as goal antecedent, `L2` (valid): accepted.
- Instance route, `A1.tla` + `A1Inner.tla` (the instantiated module has a contradictory ASSUME, its lemma is false without it). `BY I!L, I!NAssm, EEElim`, `<1> USE I!NAssm`, module-level `USE I!NAssm`: the rule step is accepted each time, and each time the support obligation `PROVE I!NAssm` fails (`isabelle false`): the name of the instantiated assumption is a definition without a fact behind it (`localize_axioms`), so citing it creates an obligation. `BY I!L, EEElim DEF I!NAssm`: refused (lead not usable). 4/15 failed.
- Two levels of INSTANCE with assumptions at each level, `A4.tla` + `A4Mid.tla` + `A4Inner.tla`: `R!J!L` is imported with the three leading hypotheses in the right instances (`K2 = K2`, `K2 = K2`, `K \in Nat /\ K > 5 /\ K < 3`), `R!ML` with the two of the middle module; T1, T2 are refused for the missing one. (T3 is accepted from `R!ML`, whose proof fails in `A4Mid`: the usual trust in imported theorems, not a finding.) Same with SANY.
- The documented use, `A6.tla` (valid): `BY I!L, I!NAssm, KAssm, EEElim` and `BY I!L, KAssm, EEElim` are completely proved with both parsers.
- Variable of the same name (default parser), `A2.tla`: `ASSUME x = 0, NEW VARIABLE x PROVE x = 0` is proved by none of OBVIOUS, Zenon, SMT, Isa, PTL (the backends rename the inner x).
- Backends on such a fact, `P1.tla`: ten false theorems that would follow if PTL, Isabelle, Zenon or SMT dropped the leading hypothesis of a cited `ASSUME P, NEW VARIABLE h, H PROVE C` when instantiating it for the context variable h: none is proved. `P2.tla`: the three valid uses are proved (also upstream).
- A leading hypothesis that is itself a sequent or contains `\EE`: [READ] it is compared with `eq` like any formula; as an untagged assumption a sequent with a variable is refused by `clean_ctx` (see C4 for the state-level case); [ARG] as above. Not run with a SANY-legal module (a nested ASSUME cannot be made "available" other than by an identical usable fact).

### (b) `splittings` / `split_goal`

[READ] Only the right-hand side of `=>` is split, the antecedent only into its conjuncts; `~F` gives the antecedents of F and the conclusion FALSE. Used: goal of every rule (complete splitting; the antecedents are ignored by EEHistory, EEClock, EEPace, are available facts elsewhere); conclusion of S (`sequent_fact`, line 1354); body of `\AA` / of `\EE` in AAIntro / EEIntro-eq; the usable fact of EEElim; AAElim tries all readings and takes the available facts of each reading with its own antecedents (line 1858). In every use an antecedent is something ASSUMED (for the goal, the body) or REQUIRED to be available / a conjunct of the quantified body (for S); nowhere is a conclusion moved to the hypothesis side.

[RUN] `C2.tla`: `S1` (`~(\EE h : [](h = x))` with a lemma about another body), `S2` (extra hypothesis `[](x # 0)` in a lemma with a negated conclusion), `S3` (lemma `[](h = x) => ([](x = 0) => [](x = 0))`: the conclusion of the goal offered as a hypothesis), `S4` (`\AA` only as the antecedent of a usable implication): all refused. The de-duplication of equations in EEIntro-eq [READ lines 1662–1682]: `(i, t)` is recorded once per `eq`-class and exactly one class per variable is required; two different equations for one variable are still refused (existing test `tquant_eeintro_eq_two_equations_stest`).

### (c) `close_mp`

[READ] Least fixpoint from the available facts; an implication fires only when every conjunct of its antecedent is already there; antecedents are never split or assumed; `~A` is not read as an implication. One call site (line 1569, `rule_eei_var`). [ARG] everything obtained holds at the current behavior, which is all the first form of EEIntro needs (no condition on context or antecedents).

[RUN] `C2.tla` `M1` (circular: `(F(v) /\ B) => F(v)`), `M2` (antecedent is the negation of an available fact), `M3` (one conjunct of the antecedent not available): refused. `D3.tla` `M3`: refused; `M1`, `M2` valid, accepted (finding D2).

### (d) EEHistory after the relaxation

[READ] `rule_history` (2014–2082): body is exactly two conjuncts after flattening; `h = f` with f lowered; `[][act]_sub`; `act` is exactly `h' = g`, or exactly two conjuncts, one `upd` and one `changes_any` about a candidate of `subscript_candidates sub`; f, v0 of level <= 1, g of level <= 2, `safepos`. `mk_junction` flattens after every unfolding and after every beta-reduction (`self d r`, line 265), so a conjunction hidden in a definition or passed through an operator is counted.

[ARG] as in the comment; in the first form every step satisfies `h' = g` because g does not depend on the new value of h; in the second form "v changes" is equivalent to each of the five spellings for a candidate v0, and each candidate is unchanged iff the rest of the subscript is.

[RUN] `C3.tla`, 14 false or ill-shaped goals, all refused: h' through an operator parameter (`Nx(h)`), through LET, EXCEPT, CHOOSE, under ENABLED; a second conjunct hidden in a definition (`Upd(h)`) or passed through `Two(_, _)`; "changes" about y with the subscript about x; `UNCHANGED x`; `~(x' # x)`; initial condition that unfolds to two conjuncts; subscript without h; `h' # h` as the change conjunct; subscript `<<h, h>>`. `K3.tla`: nine natural valid updates accepted with both parsers (EXCEPT with `@`, records, Append, set union, Cardinality, LET, ENABLED without h, tuple subscript); the disjunctive action `UNCHANGED y \/ h' = h + 1` is refused (valid, not of the shape).

### (e) `find_witness`

[READ] 1479–1537: the verdict on a complete list is `admissible ps && accept (instantiate v body ps)`; `admissible` re-checks length, membership in `fresh_variables v quant` and pairwise distinctness; `accept` is applied to the instance of the whole body (`List.for_all (has_avail av) (conj inst)` for EEIntro, `eq inst g0` for AAElim). `targets` and `pieces` only restrict which lists are tried; `tick` raises `Refuse`. After a success both callers still run `param_free` and `check_wf`. `quant` is the whole quantified formula in both callers (`g0`, resp. the `\AA` fact).

[RUN] `C3.tla` `W1` (needs a non-injective witness), `W2` (`\EE a : [](a # a)`), `W3` (witness occurs in the `\AA` fact): refused.

### (f) EEPace, and EEClock after the sharing of helpers

[READ] `rule_pace` (2184–2233): exactly three conjuncts; exactly one `is_clock_init`, exactly one `Tsub (Box, ..)`, exactly one `is_clock_fair`; action exactly two conjuncts, `is_tick` and `t \/ U` (a two-element `List (Or, ..)` with one element the bound variable), U about a candidate of the subscript; `level_at_most .. 1 v0`; `check_wf`. `lower 1` in `subscript_candidates` excludes t from v after unfolding. `rule_clock` is textually the function of commit 30874563 with its local helpers moved out (compared with `git show 30874563:src/expr/e_tquant.ml`): not laxer.

[ARG] redone: rho = s0, s0, s1, s1, ...; t = FALSE, TRUE, ...; inner steps leave every variable but t unchanged, hence v (level <= 1, no t: state function of the other variables; an ENABLED in v does not mention t, so its value does not depend on t); outer steps start with t = TRUE. The goal antecedents are ignored and need no condition: the conclusion holds of every behavior, whatever else the antecedents say about the variables of v. A STATE parameter as v is fine under the substitution reading (an instance cannot capture the bound t); the parameters of other levels are refused by the level check.

[RUN] `C1.tla`, 18 goals, all refused, same with SANY: v mentions t through an operator (`V(t)`); U about y with subscript x; `~t \/ ..`; tick `t' = t`; disjunct `t'`; three disjuncts; extra action conjuncts; subscript `t`; `x' = y`; a fourth conjunct `[](x = 0)`; `<>[][..]_t` for the fairness; negated goal; `\AA`; U about x with subscript `<<t, x, y>>`; EEClock with fairness subscript x, without `[]`, with a fourth conjunct `t = TRUE`, with `x' = x` in the action. `D1.tla`: the examples of `TLAPS.tla` (EEPace, EEClock from EEPace, EEIntro with an implication, EEProphecy, EEHistory) are all proved with both parsers. `X5.tla`: after a module-level `USE EEClock` an `OBVIOUS` obligation is decided by the rule (refused for `FALSE`), never accepted without check.

### (g) Budget and timeout

[READ] `Too_large` is not `Refuse`; the handlers inside the rules are `with Refuse` only (lines 1124, 1208–1216, 1236, 1249, 1254, 1697, 1717, 1720, 1786, 1887); `show` and `has_witness_mark` re-raise the three asynchronous exceptions; `fuel` stays negative once exhausted; a lazy value that raised raises again; every exit of `check` other than the normal return is `Refused`. `rule_aae` evaluates all readings eagerly, so an exhaustion in any reading refuses the step.

[RUN] `G1.tla` (a definition with 2^24 copies): EEIntro (two forms), AAElim (two readings) and EEElim on false goals: all three refused with "too large after expanding all definitions". The timeout path was read only.

### (h) Wildcard cases

[READ] Enumerated the 86 wildcard arms of lines 1–2490. `unfold`, `parts`, `slevel`, `check_assumptions`, `sequent_fact`'s hypothesis kinds match every constructor of `E_t.expr_` / `hyp_` explicitly (`parts` and `unfold` have no catch-all at the top; `slevel` ends with `Apply _ -> refuse`). `occurs`, `occurs_range`, `tops`, `wf` recurse through `parts`. The remaining wildcards default to the restrictive answer: `si` (891: refuse), `safepos` (944: false), `eq` and its helpers (false), `const_operator` (None, hence refuse), `is_const_symbol` (false), `param_free` (592: refuse), `slevel_builtin` (803: constant builtin with checked arity, else refuse), `boxed_equation`, `changes`, `unchanged_any`, `subscript_candidates` (None), the shape tests of the rules (refuse). The only wildcard with a permissive reading is `rule_prophecy` line 2306 (`| _ -> (None, rest)`: no guard), where the rest is then the predicted action and must match the premise; unchanged since round 1. `check_builtin_arity`'s `None -> ()` is for the TLC builtins, which `slevel` refuses and `safepos` excludes (`is_const_builtin`). `FreshTuply` is refused in `make_view`, `unfold` (context and nested sequents) and `parts`.

### Other probes

- `X3.tla`: `PICK c : [](c = x)` from `\EE h : [](h = x)`, `WITNESS 0` for `\EE h : ~ENABLED (h' # h)`, `TAKE h` for `\AA h : ..`: none proved.
- `X2.tla` + `X2M.tla`: the lambdified ENABLED of an instantiated module binds the prime of an `\EE`-bound variable (`LAMBDA x_1, h_1 : h_1 # h /\ ..`) and removes the prime of a rigid bound variable (`c # c`): both correct.
- `X1.tla` + `X1M.tla`: a module with `~ENABLED (c' # c)` is not taken for a constant module; `c <- x` is rejected by both parsers.

## 3. Not covered

- The provenance tag (INV) and its assignment sites, laundering, time flags beyond the cases above, fingerprints and stored results, coalescing and the PTL / first-order treatment of nested sequents, the level check of INSTANCE, ENABLED under nested INSTANCE: other lenses. I relied on INV where the arguments above say "tagged".
- EEProphecy beyond reading how the goal splitting reaches it (its premises may now be antecedents of a curried or negated goal; they are needed at the current behavior only).
- Parametrised INSTANCE of a module with an ASSUME: citing a theorem of such an instance stops tlapm with `Failure("Expr.Levels: ARITY")`, also with `run-main` (`A3.tla`, `A3b.tla`); nothing can be attacked there.
- The `Internal_timeout` path with a real alarm; the inline unit tests were not re-run.
- A SANY-legal module in which a leading hypothesis is a nested ASSUME (read only).
- `-C`, the LSP server, Toolbox line ranges.
- Upstream, seen in passing: with `--parser sany`, `DEF I!NAssm` (name of an assumption of an instantiated module) aborts tlapm with `Sany.Conversion_failure ... Invalid definition reference in BY proof` (`A7.tla`), also with `run-main`; the default parser accepts it.

## 4. Files

`/home/user/ee-work/redteam2/relaxations-pace/`:

| File | Role |
|---|---|
| `r.sh`, `run.sh` | runners |
| `A1.tla`, `A1Inner.tla` | instantiated assumption cited / USEd / DEF'd without proof (instructive failed attack 1) |
| `A5.tla` | index arithmetic of leading hypotheses (2) |
| `C2.tla` | hidden lead, readings of implications and negations, `close_mp` (3) |
| `P1.tla`, `P2.tla` | backends on a cited fact with a leading hypothesis (4) |
| `C1.tla`, `C3.tla` | EEPace / EEClock look-alikes; EEHistory and witness search (5) |
| `A2.tla`, `A4*.tla`, `A6*.tla`, `A3*.tla`, `A7.tla` | same-name variable; nested instances; documented use; parametrised instance and DEF (upstream crashes) |
| `K4.tla`, `K2.tla`, `D2.tla`, `D2s.tla`, `D3.tla` | findings C1, C2; C3; C4; D1; D2 |
| `K1.tla`, `K3.tla`, `D1.tla` | completeness probes; documentation examples |
| `G1.tla`, `X1*.tla`, `X2*.tla`, `X3.tla`, `X5.tla` | budget; constant module; lambdified ENABLED; PICK / WITNESS / TAKE; module-level USE of a pragma |
