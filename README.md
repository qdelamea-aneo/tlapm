The TLA⁺ Proof System
=====================
[![Build & Test](https://github.com/tlaplus/tlapm/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/tlaplus/tlapm/actions/workflows/ci.yml)

This repository hosts what is collectively called the TLA⁺ Proof System, or TLAPS.
It consists of the TLA⁺ Proof Manager `tlapm` that interprets TLA⁺ proofs & manages their state, as well as interfaces to automatic backend provers such as [SMT](https://en.wikipedia.org/wiki/Satisfiability_modulo_theories) solvers like [Z3](https://github.com/Z3Prover/z3), the [tableau](https://en.wikipedia.org/wiki/Method_of_analytic_tableaux) prover [Zenon](https://github.com/zenon-prover/zenon), the [Isabelle](https://isabelle.in.tum.de/)/TLA⁺ object logic, and the LS4 decision procedure for [propositional temporal logic](https://plato.stanford.edu/entries/logic-temporal/).

TLAPS development is managed by the [TLA⁺ Foundation](https://foundation.tlapl.us/).
For documentation, see http://proofs.tlapl.us.
For information on TLA⁺ generally, see http://tlapl.us.

Installation & Use
------------------
Past versioned releases can be downloaded from the [GitHub Releases page](https://github.com/tlaplus/tlapm/releases).
For the latest development version, download the builds attached to the [1.6.0 rolling pre-release](https://github.com/tlaplus/tlapm/releases/tag/1.6.0-pre) or follow the instructions in [`DEVELOPING.md`](DEVELOPING.md) to build TLAPS from source.

Once TLAPS is installed, run `tlapm --help` to see documentation of the various command-line parameters.
Check the proofs in a simple example spec in this repo by running:
```sh
tlapm examples/Euclid.tla
```
Documentation is hosted at http://proofs.tlapl.us, or can be viewed locally from this repository starting at [`doc/web/index.html`](doc/web/index.html).

Known Limitations
-----------------
The default parser accepts some modules that are not legal TLA⁺, for instance ones where a bound of a quantifier uses a variable of the same quantifier, or where `NEW x` hides a constant, a variable or a definition `x`.
Check a module with SANY (or `tlapm --parser sany`) before relying on its proofs.
An ordinary run says that all obligations are proved also when a proof is missing or `OMITTED`; use `--strict` or `--summary`.

Not supported, with an error or a failed obligation:
- `RECURSIVE` definitions, `TAKE` and `PICK` with a tuple of identifiers, and `[]ASSUME ... []PROVE`.
- `INSTANCE M` where `M` extends two modules that both declare a constant or variable with the same name. These are two declarations, and the instance could replace only one of them.
- `EXTENDS N` or `INSTANCE N` where `N` is a submodule of a module that is extended, and there is also a file `N.tla`, or another extended module contains another submodule `N`.
- A file such as `Naturals.tla` that replaces a standard module, next to `EXTENDS Integers`, which is built in. The option `--prefer-stdlib` ignores the file.
- Modules that instantiate each other in a circle.
- `ENABLED` of an instantiated module with the SMT backend. Use `ExpandENABLED` or PTL.
- `NEW x` in the scope of another `NEW x`. SANY only warns, and `x` means the first one.
- With `--parser sany`: names of parts where an identifier would mean another declaration ("The identifier ... is not the one that has this name here"), or that contain a name which cannot be used there, like a `LOCAL` definition of another module or one that another definition hides ("... is not visible here", "... cannot be named here", "Another meaning of ... hides the one needed here").
- With `--parser sany`, also a file that contains one of these legal forms: `INSTANCE` in a `DEFINE` step; an instance with an operator as parameter, like `I(F(_)) == INSTANCE M`; in a `LET`, `J == INSTANCE M WITH ...` where `M` contains `ENABLED`, `\cdot`, `WF` or `SF` or another `INSTANCE` with a substitution, and the name `J!T` of a theorem of `M` that is an `ASSUME`/`PROVE`, or with parameters of `J` if `M` contains no definition; the name of a part with `ENABLED`, `\cdot`, `WF` or `SF` of a definition of an instance, like `I!C!1`. The default parser accepts these.
- Subexpression names in a `SUFFICES` step, such as `<1>1!1`.
- With the SMT backends: `{e : a \in S, b \in T}` in some obligations, and numerals from 2^62.
- With Zenon, Isabelle and PTL: numbers above 100000. Use an SMT backend.

A name that is defined already keeps its meaning if an `INSTANCE` gives it another one, with a warning, as in SANY. The same holds for the name of an assumption or theorem that an `ASSUME` or a `THEOREM` uses again, and for a constant or variable that is declared again in the same way, also in a submodule. If two extended modules give a name different meanings, then it has the meaning from the module that `EXTENDS` names first, also if both declare a constant or variable: these are two constants or variables.

Let `M` be a submodule that extends the module that declares `c`, where the enclosing module extends it too. An instance `INSTANCE M WITH c <- e` replaces `c` also in the definitions of the enclosing module that `M` uses. Its theorems assume for `e` what the enclosing modules assume about `c`, with a warning.

A module is searched in the current directory, in the directories `-I` in their order, in the directory of the root module, and then in the library. A file with the name of a module of the library replaces it, with a warning. The rules `EETrace` and `EEInsert` do not depend on this file: they accept only the two formulas of the module [`AuxKernel`](library/AuxKernel.tla) of the library, after the definitions are expanded.

The limitations of the PTL backend and of the rules for `\EE` and `\AA` are in the comments of the module [`TLAPS`](library/TLAPS.tla).
A report on `\EE` and `\AA`, in French, explains how to use them, how they are checked, and what remains to be trusted: [`doc/temporal-quantifiers/rapport`](doc/temporal-quantifiers/rapport/README.md).

Developing & Contributing
-------------------------
For instructions on building & testing TLAPS as well as setting up a development environment, see [DEVELOPING.md](DEVELOPING.md).

We welcome your contributions to this open source project!
TLAPS is used in safety-critical systems, so we have a contribution process in place to ensure quality is maintained; read [CONTRIBUTING.md](CONTRIBUTING.md) before beginning work.

Authors
-------
The following people were instrumental in creating TLAPS:
- [Kaustuv Chaudhuri](https://chaudhuri.info/) (@[chaudhuri](https://github.com/chaudhuri))
- Denis Cousineau
- [Damien Doligez](http://cambium.inria.fr/~doligez/) (@[damiendoligez](https://github.com/damiendoligez))
- [Leslie Lamport](https://lamport.azurewebsites.net/) (@[xxyzzn](https://github.com/xxyzzn))
- [Tomer Libal](https://tomer.libal.info/) (@[shaolintl](https://github.com/shaolintl))
- [Stephan Merz](https://members.loria.fr/Stephan.Merz/) (@[muenchnerkindl](https://github.com/muenchnerkindl))
- [Jean-Baptiste Tristan](https://jtristan.github.io/) (@[jtristan](https://github.com/jtristan))
- [Hernán Vanzetto](https://www.cs.yale.edu/homes/vanzetto/) (@[hvanz](https://github.com/hvanz))

License & Copyright
-------------------
Copyright © 2008 INRIA & Microsoft Corporation  
Copyright © 2023 Linux Foundation

Licenses:
- Main codebase licensed under [2-Clause BSD](LICENSE)
- Contents of [`translate`](translate) directory licensed under LGPL2.1+LE

