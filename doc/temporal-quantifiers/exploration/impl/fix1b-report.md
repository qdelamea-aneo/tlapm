# fix1b: time of cited names (bug 1), levels of INSTANCE substitutions (bug 2)

Branch `ee/fix1b-core`, not pushed. No co-author/session trailers, as the task asked.

    0aa9ff10 Check the levels of the substitutions of INSTANCE
    41e4e3c3 Do not underestimate the level of instantiated expressions
    f91aef57 Test the levels of the substitutions of INSTANCE
    3f1a2b45 Take the time of a cited name from its fact in the context
    7eac7284 Test the time of cited names that are not facts in the context

## Bug 1: time of a cited name

Root cause (verified). `gen_step Use` read the time from `Defn (_, Proof tm, ..)`. Every other producer in the
contexts used by `P_gen` (finished theorems, `use_assertion`, `prove_assertion`; SUFFICES/CASE/PICK/HAVE/TAKE reduce to
these) puts `Fact (Ix 1, _, tm)` right after the Defn. Two do not: theorem T inside its own proof (`M_gen.generate`), and
the assumptions of an instantiated module (`M_elab.localize_axioms`). For those, the support obligation is proved in the
current scope, possibly from Now assumptions, but `Always` was recorded.

Change. `src/proof/p_gen.ml`: new `cited_time`, used by `gen_step`. If the fact follows the Defn, take the time of the
FACT. Otherwise take the time of the scope; in a Now scope, a `Proof` name gets `Always` only if
`Temporal_props.compute_time` says that its body is closed under suffixes.

Soundness. (1) With the fact in the context, the name holds at that fact's time whatever the support obligation says.
(2) Without it, the support obligation shows the formula at the time of the scope. (3) If F is closed under suffixes,
F now implies []F; this relies on `compute_time`, already trusted for assumptions.

Completeness. Lost: nothing legitimate was found. A name without a fact and not closed under suffixes is now Now in a Now
scope. Gained: axioms and enclosing-module theorems (kind `User`, with a fact) keep `Always` in a Now scope.

Attacks. 19 modules V01-V19: depth 2/3, SUFFICES, CASE, PICK, HAVE, USE, USE at module level, DEFINE alias, later theorem,
mutual citation, step cited in its own proof, instance axiom through EXTENDS, instance theorem + axiom. None is proved.
V01, V02, V03, V12, V15 are fully proved by unmodified upstream; the others fail there too. Later theorem/mutual citation is
an error (`Operator "T1" not found`). A temporal ASSUME is rejected already (assumptions must be level 0).

## Bug 2: levels of INSTANCE substitutions (#213)

Root cause (verified). `M_elab.instantiate` had no level check. Upstream only had tests recording the problem (c8ddc44a)
and the check that ASSUME is constant.

Change.
- `src/module/m_elab.ml`: `is_constant_module`, `check_substitution_levels`, called by `instantiate` before lambdification,
  so it covers named, unnamed, implicit, LET and DEFINE instances. Message in the style of SANY; exit code 3.
- `src/expr/e_substitutive.ml`: `is_leibniz`.

Further false theorems found with the default parser while testing, all proved by upstream, all closed:
- Non-Leibniz operator for a constant operator of a CONSTANT module (`P <- LAMBDA a : a' = a`) proves x' = x. So "no
  restriction for constant modules" is not sound for operators. SANY requires Leibniz operators; now tlapm does too.
- `Expr.Levels` identifies arguments by name; name capture after instantiation gave level 0 to a state function, which
  proves x' = x in spite of the new check. Fixed in `e_levels.ml` (Lambda).
- An ENABLED of a nested instance (`EnabledWrapper`) had level 0; proves ~ENABLED (x' # x). Now level 1 (`CdotWrapper` 2).
- `I(a) == INSTANCE M WITH c <- a`, D == ENABLED (c' # c): `~I(x)!D` is proved. SANY rejects the application I(x)!D.
  New `primed_parametric_constant` (see "refused").

Soundness. In a constant module every definition and theorem is constant, so a theorem holds for all values of the
parameters, hence for the values of any expression, provided operators are functions of the value (Leibniz). In another
module, constants stay constant and variables stay state functions.

Refused beyond the TLA+ rule (default parser only): a parameter substituted for a CONSTANT c when c occurs under a prime
(explicit, UNCHANGED or subscript) inside ENABLED, WF, SF or \cdot of a definition of M, or anywhere inside an ENABLED or
\cdot that M itself got from another INSTANCE. Such a module can be legal; it still works with `--parser sany`.

More liberal than SANY: a constant module whose PROOFS contain nonconstant steps is still a constant module (proofs are not
instantiated); SANY rejects a state-level substitution there.

The two red-team reproductions, I01 and I02 are rejected with the default parser.

## Suites

|                                   | default parser | SANY |
|-----------------------------------|----------------|------|
| soundness (`*_stest`)             | 274/274        | 274/274 |
| fast                              | 220/220        | 219/220 |
| do_tests soundness_tests (`*_test`) | 23/23        | 23/23 |
| do_tests regression_tests         | 3/3            | 3/3 |

266 - 1 (renamed) + 9 new = 274. The SANY failure in fast is `nested_sequent_lemma_ptl_test` (SANY: "[] followed by action
not of form [A]_v"); the unmodified upstream binary gives the same SANY error on it, and the file has no `sany-rejects:`.
In a first complete run, 4 new rejection tests failed with the default parser because of a wrong expectation of mine
(`nostderr: status:proved`, but the inner module proves its theorem). I removed that line and reran the `*_test` files.

Outcome changed: `instance_constant_level_stest` (was `known:`), now `instance_constant_level_test`, expects the rejection;
`instance_constant_primed_definition_test` expects the rejection.

Examples: 39 modules, full proofs, upstream against new, default parser, 400 s limit. No module is rejected. Same counts
except Bakery.tla (8/76 failed before, 6/76 now; probably solver timeouts, not investigated). BPConProof.tla timed out with
both, so its proofs are not compared; it is accepted. `dune build @src/runtest` fails with the same differences on 6cba143e.
Not run: test/medium, test/slow.

## Open

- With the default parser, levels are not checked where a parametrised instance is applied (`I(x)!D`). Only the ENABLED/\cdot
  case is closed. `BY I(x)!T` fails its support obligation, as before.
- A parameter substituted for a VARIABLE can be applied to an action (`I(x')!D`), an ill-formed formula. Not explored.
- `BY M!CA` with `--parser sany` still aborts with Conversion_failure (refusal, not unsound).
- `Errors.fatal` exits with code 0, so the older -+-> rejection looks like success to scripts. Not changed.
- `P(q) == INSTANCE M` with M having an ASSUME still hits the `naxs > #cx` assertion (red-team F5).
- F3 of the red team (`(*{_}*)` suppression) not touched.
