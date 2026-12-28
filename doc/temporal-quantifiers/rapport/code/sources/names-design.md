> Copy of the working document `ind/names/design.md`. Absolute paths were shortened, nothing else was changed. The paths, the binaries `run-*` and
> the scripts that it names belong to the working directory, which is not in the repository.

# Names between modules: the design (version 4)

Code: `src/module/m_scope.ml(i)` (data) and `src/module/m_elab.ml` (`extend`,
`closed_module`, `instantiated_body`, `normalize_in`); `extendees` in
`src/sany/sany.ml`. `M_flatten` and the stage `Flat` are removed.
Earlier versions: `v2/design.v1.md`, `v2/design.v2.md`, `v3/design.v3.md`.
Version 4 keeps the design of version 3 and corrects R5 and R6 (audit names-3):
which hypotheses an instance adds, and which it need not add.

## 1. How modules were stored and copied, and what was wrong

A parsed module is a list of units with *names*. `M_elab.normalize` turns the
names into indices of the context and expands the instances.

- `INSTANCE X` took the **elaborated** body of `X`, shifted it and substituted.
  Nothing in such a copy is looked up again.
- `EXTENDS X` (`M_flatten`) took the units of `X` **as written**, and the module
  that extends `X` looked their names up again, in its own scope. Upstream took
  the last hypothesis with the name. Our earlier fix stored with each unit the
  module where it is written and reconstructed, by comparing *positions in the
  context*, what a name meant there.

A position is not the time when a name got its meaning: hence FALSE in mg1-mg4
and we6, and legal modules refused (mg5, mg8, we1-we5).

## 2. The design: one elaboration, and copies that are only renumbered

**R1. A module is elaborated once**, in the scope where it is written. Its
elaborated body contains no name that anything looks up later. `EXTENDS` copies
these elaborated units, as `INSTANCE` does (`extend`: one loop over the body,
with one substitution that renumbers the indices).
Version 2 elaborated a submodule a second time to get its closed form (R4).
The second elaboration was not the same one: see R4.

**R2. Same identity, same meaning.** Each elaborated unit has an identity
`(module, serial)` (`M_scope.unit_prop`), given when the unit is made: written
in a module, or made by an instance. Copies by `EXTENDS` keep it. A unit whose
identity the context contains already is not copied; the indices of the units
after it are redirected to the one that is there.
Two declarations of a name in two modules are two declarations, always. This is
what SANY's graph says and what TLC does (z2, z3, dd4 are FALSE otherwise).
*Proof of the lemma*, by induction on the body of a module: a unit refers only
to (a) earlier units of its module, which are copied or found again by identity,
hence have the same meaning, or were replaced by a definition with the same
text in the same context, hence of the same value; (b) in a submodule, the
context of the submodule, which is a prefix of every context that receives its
units. No other step changes what an index of a copied unit refers to. Each
identity is given in one elaboration (R1), so it cannot be given to two texts
(s1 of names-2 had two, because a submodule was elaborated twice).

**R3. The scope is a value, not a search.** `M_scope.t` is a persistent map
from names to meanings. A submodule starts with the map of the place where it is
written, all entries marked `inherited`. What the enclosing module defines
later is not in this map. A name has one meaning, SANY's: the first one
(section 3).

**R4. The closed form of a submodule is computed from the elaborated one.**
Let U be a submodule in the context G, and let U extend a module A that an
enclosing module extends too. In U the units of A are those of G, so they are
not in the body of U. `extend` records them (`known.imports`). Other modules
see U with copies of them in front, in the order of G, and with the references
of U redirected to the copies (`closed_module`, `M_scope.closed_prop`). A copy
exports its name if the name has this meaning at the end of U.
- `EXTENDS U` finds the copies again in the context by their identity, always,
  because the context begins with G. What remains is the elaborated body.
- `INSTANCE U`: R5.

In the closed form a shared variable x occurs twice: as the x of U, and in the
definitions of G that U uses. No computation is invariant under that: the
rewriting of `ENABLED (Foo /\ x' = 2)` makes two bound variables of it. That
was cause 1 of the audit names-2 (s1, s2, s8-s10, t1, j2, s2c). So the closed
form is only a *format*. Nothing is elaborated, instantiated, rewritten or
compared in it. `EXTENDS` and `INSTANCE` first make one x of the two.
The copies come first, so all assumptions of A precede the theorems of U. This
was cause 2 (s3, s5, s11, t3, t5, j3, q2): in version 2 the order was the one of
the clause EXTENDS, and an assumption that came after a theorem was not one of
its hypotheses.

**R5. An instance discharges what it replaces** (`instantiated_body`), like the
end of a section in Coq. Let `J == INSTANCE U WITH ...` be in the context C,
which begins with G. For each declaration c that U shares with G:
- the instance keeps c (`c <- c`): c is the one of the context. The definitions
  of A get names `J!D`; the assumptions of A are assumptions of C, so the
  theorems need not assume them.
- the instance replaces c by e: c becomes a declaration of the module, *in front*
  of the body. Everything in G that depends on c and that U needs is
  generalized with it: the definitions of G that U uses are copied into the
  body (without a name, always expanded), and so are **all** assumptions of G
  that depend on c and that U does not have by EXTENDS. As assumptions of the
  module they become hypotheses of all theorems of the instance.

"The assumptions of G" are those that were known *where U is written*, because
only these can be used in the proofs of U. They are stored with U, by identity
(`M_scope.assumptions_prop`). The context C of the instance can contain more in
front of U, if U comes from a module that is extended after another one (b6).
Version 3 took all assumptions at positions before U: once more a position in
place of a time (section 1).
"Depends on c" is computed for hypotheses of C. An index of a bound name is not
a position of C (`references`; x1, x2, x5: a crash, or an unrelated theorem as a
hypothesis).

After this step each declaration occurs once, and the rest is the instance of a
file, unchanged: check of levels, rewriting of `ENABLED` and `\cdot`,
substitution of the expressions, hypotheses.
So e is substituted last; version 2 replaced c in G first (cause 3: s4, and v1,
where a constant module was no longer seen as one).

*Soundness.* A theorem T of U follows from the assumptions of G and those before
T in the body of U. Let H be the assumptions of G that depend on c. `H => T`
follows from the other assumptions, which do not mention c, so it holds for all
values of c: `H[e] => T[e]`. The assumptions of A are in H, and are found in the
closed form before T. Theorems of G follow from its assumptions. (For a c that
is a variable, and for a variable replacing the constant of a constant module,
this is the usual rule for instances. An assumption is constant.)

*Meaning.* `J!F` for `F == <<D, c>>`, where D is a definition of the enclosing
module that depends on c: D[e]. Version 2 refused this as unclear, because TLC
prints the old value for a constant D. It is not unclear:
- Specifying Systems (p. 37-40): the instance is a substitution in the fully
  expanded definition. SANY has one symbol c, and the substitution is around the
  body of F.
- TLC replaces a variable in definitions of the enclosing module, and a constant
  too if the definition has a parameter or is recursive (`v3/tlc`).
- For a constant D without parameters TLC uses a value computed before. That this
  is an artefact is seen in `v3/tlc3`: U extends A, `F == D` is in A, and TLC
  prints `J!D = 15` and `J!F = 11`.

Upstream keeps the old D (its default parser refuses most of these files), so it
proves `I!E = <<c>>` in `names_instance_definition_stest`, which is false.

**R6. What the module assumes itself is not a hypothesis.** An assumption of an
instantiated module becomes a hypothesis of its theorems, unless the
instantiating module has an assumption with the same meaning
(`known_assumption`): bb5, bb6, k4b (`J!U BY J!U`).

- *The same meaning* (`same_meaning`): equal, when two names of definitions with
  equal bodies in the same context count as equal. Version 3 compared the texts.
  They differ if the assumption uses a definition, because the instance has its
  own copy of it: with `D == c = 1`, `ASSUME Ax == D`, the hypothesis is `J!D`
  and the assumption is `D` (h1). Bodies are compared, not identities, so an
  assumption that the module writes itself counts too. Declarations are equal
  only if they are the same hypothesis of the context, so nothing is equal after
  c has been replaced by something else.
- *When it is asked.* Where the instance is written: the hypothesis is not added.
  A module that extends or instantiates this module gets the answer (l1, l2, v3).
  A module that extends it can know more: Main EXTENDS A, B, where A has Ax and B
  has `I == INSTANCE A` (w1). The hypothesis cannot be removed from the copy of
  I!T, because Ax can come after it (`EXTENDS B, A`), and then an instance of Main
  would not give it to I!T (cause 2 of names-2). So the question is asked again in
  the proof: `BY I!T` cites also the assumptions of Main that are hypotheses of
  I!T, and expands the definitions in which the two forms differ
  (`with_known_hypotheses`). This only adds facts that a proof could cite
  itself, so it is sound whatever `same_meaning` answers.
- *Soundness* of the first case: the two formulas have the same expansion in the
  same context, and the assumption precedes the instance. If the module is
  instantiated itself, the assumption becomes a hypothesis of all theorems after
  it, also of those of the instance.

With SANY the assumptions of extended modules were converted twice (`sany.ml`).

**R7. What has no name is always expanded.** A definition whose name means
something else gets a name that nothing refers to and is expanded in all proofs,
like a LOCAL definition (f1-f5). The same holds for a definition of the
enclosing module whose name an extended module takes in a submodule: it is
expanded in the proofs of this submodule (`M_scope.hidden_prop`, `M_gen`; v5,
v6). A LOCAL definition is identified by its text only with a definition of the
same status (d6). Instances of LOCAL definitions were marked as expanded but
hidden, so that they were not (upstream, lh).

**R8. SANY parser: the written order.** SANY's XML lists the extended modules in
alphabetical order. The order is read from the file (`extendees`); if the names
do not agree with the XML, this is an error (b2, o1).

## 3. A name that has a meaning already (SANY's rules)

Checked with SANY on small modules (`q/`, `v2/k`, `v2/r`), with its XML, and at
random (`v2/fam.py`: the values of all names according to the XML).

| The module ... | SANY | here |
|---|---|---|
| defines an operator with the name | error | error |
| declares it again, same kind and arity (also in a submodule) | warning, first meaning | first meaning (en1, tw5) |
| declares it otherwise | error | error |
| names an ASSUME/THEOREM like an earlier one | warning, first meaning, also in the proof | the same (na3, na4, rt2, rt3) |
| names an ASSUME/THEOREM like a definition | error | error (rt4) |
| gets it from an INSTANCE | warning, first meaning | the same |
| extends a module that exports it, after inheriting it | the extended one | the same (mg1, mg5) |
| extends two modules with different meanings of one kind | warning, the first | the same, with a warning |
| extends two modules with meanings of different kinds (definition, declaration, theorem) | error | error |
| extends two modules with different submodules of this name | warning, the first | **error where it is used** |
| uses a submodule of an extended module, and a file has this name | the submodule, or the file (m16) | **error** |
| instantiates a module that has two declarations of the name | replaces the first only; the other one is undefined | **error** |

## 4. Why this and not something else

- *Keep upstream and refuse every collision*: refuses legal modules that upstream
  proves (LOCAL helpers with the same name, mg5), and does not say what a name
  means in a submodule that is read again later.
- *Repair version 2 case by case* (order the assumptions, rewrite ENABLED before
  replacing, stop if one ENABLED reaches both variables): each repair is right,
  but the second elaboration stays, and with it the question which other
  computation sees two variables.
- *No closed form, only a list of exported names*: this was version 1, which
  forgot some. Here the units are recorded by the only function that reuses
  units of the context, and the names are those of the scope at the end.
- *Refuse two declarations of one name*: loses d5 and modules that upstream proves.

## 5. What is not covered

- An error for the whole file where only one name is unclear: the three bold
  rows. Upstream accepts such files.
- The theorems of an instance that replaces a declaration c assume all
  assumptions of the enclosing modules about c, because their proofs can use
  them. If one of them is not true for the new expression, the theorem is of no
  use, also if its proof did not need it: v4 (`ASSUME c > 5`, `INSTANCE U WITH
  c <- 3`). Upstream gives the theorem without hypotheses, which proves FALSE in
  u3. A warning says that the theorems have such hypotheses.
- `THEOREM I!T BY I!T` is not proved if the module of I has an assumption that is
  not one here (`v4/sem/g/3264`). As a formula, I!T is the statement of the
  theorem; what is known is this statement under the assumption. Upstream proves
  it, because there the name stands for the whole implication. The way around is
  to prove the assumption first: `<1>1. I!Ax`, then `BY <1>1, I!T`.
- `USE I!T` does not make the assumptions of the module visible that are
  hypotheses of I!T (last case of R6), only `BY I!T` does. `USE I!T, Ax` works.
- An operator declared with `RECURSIVE` cannot be used at all in tlapm, so R5 does
  not treat it.
- Two *variables* with one name were not run with TLC, only constants; SANY's
  graph has two variables.
- `.xtla` files (TLAPM_CACHE): a stored module is used as elaborated; a cache
  older than a module it depends on was unsound before and still is.
- A file and a later submodule with the same name: the first resolution is
  kept, SANY rejects the module (fm1), here it is not reported.

## 6. Checks

- `test/ocaml/names_test.ml` (in `dune runtest`, 100 families): a random family
  of modules, and a model of the rules above that is independent of the code.
  No family is refused any more. It knows only constants.
- `v4/sem/`: the generator of the audit names-3 (constants, variables, ENABLED,
  operators with parameters, assumptions, theorems; the oracle evaluates SANY's
  graph). `cls.py` lists the facts not proved that are no assumptions.
- `v4/n` (new cases), `v4/a3` (all cases of names-3), `v3/adv` (all cases of
  names-2), `v3/n`, `v3/old` (the earlier cases).
- `v4/mut.py`: seven changes of the code of R5 and R6; the tests `names_*` find
  each one.
- Suites, library and examples: `done.txt`, `logs/`.

Results with e82970f9 (`run-names`, binary 1b663cb7), with both parsers unless
noted:
- fast 315/315, sfast 45/45, soundness: all false theorems refused, reasons ok,
  library 13 files all proved, `check.sh` of the examples exit 0, cram exit 0, unit,
  LSP, cli and SANY equivalence tests ok. `test/parser` has 3 failures, the same
  number without the changes of version 4.
- `names_test`: 900 families, 0 wrong.
- `v3/old`, `v3/adv`, `v3/n`: the same results as with version 3.
- `v4/sem`, 212 families, one parser each: no family refused, 0 of 151 false facts
  proved, 124 more with earlier builds of version 4. The values not proved that
  were read contain a definition that the proof does not name, or a quantifier. The
  facts not proved have a hypothesis that the module does not assume, or are such
  a hypothesis.
