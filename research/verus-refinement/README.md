# Raffinement Verus → TLA+ en SMT-LIB comme langage commun

On veut montrer qu'une machine à états écrite en Verus raffine une machine à états écrite en TLA+. Les deux formalismes sont indépendants, mais chacun sait se traduire en SMT-LIB. On s'appuie donc sur ces traductions :

- **Verus** traduit seulement `counter.rs`, et **TLAPS** traduit seulement `Counter.tla`. Aucun des deux outils ne voit l'autre formalisme.
- Le **mapping de raffinement** et **toutes les obligations** (Init, Next, Spec, ainsi que la réciproque) sont **écrits en SMT-LIB** (`smt/refinement.smt2`) et prouvés par z3.

Exemple traité : un compteur, `x = 0` au départ, puis `x' = x + 1` à chaque pas, bégaiement autorisé.

## Chaîne de traduction

```
 counter.rs ──Verus──▶ verus_logs/verus_plain.smt2 ──export_verus.py──▶ verus_theory.smt2
                                                                  V.is_state  V.Init  V.Next  V.x
 Counter.tla ─TLAPS──▶ tlaps_logs/tlaps_{Init,Next}.smt ─export_tla.py─▶ tla_theory.smt2
   (via CounterExport.tla)                                         TLA.Init  TLA.Next  TLA.Int

             verus_theory.smt2 + tla_theory.smt2 + refinement.smt2  ──▶  z3
                                                    (écrit à la main en SMT :
                                                     mapping R + obligations)
```

**Côté TLA+.** `CounterExport.tla` énonce `THEOREM Init` et `THEOREM Next`. Ces théorèmes ne sont pas prouvables : leur seul rôle est de faire émettre à tlapm la traduction SMT de `Init` et de `Next` comme formules sur `x` et `x'`. `export_tla.py` reprend la théorie de fond de TLAPS (sorte `Idv`, axiomes `Cast_Int`/`IntPlus`, sans doublons) et λ-abstrait les deux formules sur les variables d'état :

```smt
(define-fun TLA.Init ((x Idv)) Bool (= x (smt__TLA____Cast__Int 0)))
(define-fun TLA.Next ((x Idv) (x_p Idv)) Bool (= x_p (smt__TLA____IntPlus x (smt__TLA____Cast__Int 1))))
```

**Côté Verus.** `export_verus.py` reprend le contexte de module généré par Verus : prélude, datatype `CState`, fonctions `init.?`/`next.?` sur l'univers `Poly` avec leurs axiomes de définition. Il y ajoute des alias courts :

```smt
(define-fun V.is_state ((s Poly)) Bool (has_type s TYPE%counter!t%plain.t%CState.))
(define-fun V.Init ((s Poly)) Bool (counter!t%plain.init.? s))
(define-fun V.Next ((s Poly) (t Poly)) Bool (counter!t%plain.next.? s t))
(define-fun V.x ((s Poly)) Int (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. s)))
```

Les deux extracteurs sont purement syntaxiques : couper le fichier au premier `(push)`, λ-abstraire une formule, poser des alias. Ils n'ajoutent aucune sémantique.

## Mapping et obligations, en SMT (`smt/refinement.smt2`)

```smt
(define-fun R.x ((s Poly)) Idv (TLA.Int (V.x s)))                         ; mapping
(define-fun TLA.BoxNext ((x Idv) (x_p Idv)) Bool (or (TLA.Next x x_p) (= x_p x)))  ; [Next]_x

;; O1
(assert (not (forall ((s Poly)) (=> (and (V.is_state s) (V.Init s)) (TLA.Init (R.x s))))))
;; O2
(assert (not (forall ((s Poly) (t Poly))
  (=> (and (V.is_state s) (V.is_state t) (V.Next s t)) (TLA.BoxNext (R.x s) (R.x t))))))
;; O3 : comportements  sigma : Int -> Poly  (symbole libre, donc "pour tout sigma")
(define-fun V.Spec () Bool (and (V.Init (sigma 0))
   (forall ((n Int)) (=> (>= n 0) (V.is_state (sigma n))))
   (forall ((n Int)) (=> (>= n 0) (V.Next (sigma n) (sigma (+ n 1)))))))
(define-fun TLA.Spec_of_R_sigma () Bool (and (TLA.Init (R.x (sigma 0)))
   (forall ((n Int)) (=> (>= n 0) (TLA.BoxNext (R.x (sigma n)) (R.x (sigma (+ n 1))))))))
(assert (not (=> V.Spec TLA.Spec_of_R_sigma)))
```

Chaque obligation est vérifiée dans son propre `(push)`/`(pop)`. Un résultat `unsat` signifie que l'obligation est valide.

## Résultats

| Obligation (en SMT) | Résultat |
|---|---|
| **O1** `∀s. V.Init(s) ⇒ TLA.Init(R s)` | `unsat` ✔ |
| **O2** `∀s,t. V.Next(s,t) ⇒ [TLA.Next]_x(R s, R t)` | `unsat` ✔ |
| **O3a** `∀σ. σ ⊨ V.Init ∧ □V.Next ⇒ R∘σ ⊨ TLA.Init ∧ □[TLA.Next]_x`, directement sur les définitions | `unsat` ✔ |
| **O3b** même énoncé, déduit de O1 et O2 seuls (définitions cachées derrière des symboles frais) : la règle de raffinement elle-même, prouvée en SMT | `unsat` ✔ |
| **O4** la formule temporelle Verus, traduite par Verus (`c_spec` de l'embedding verus-tla) ⇒ `V.Spec(σ)` (fichier `verus_temporal_link.smt2`) | `unsat` ✔ (avec un indice d'instanciation ; `unknown` sans) |
| **C1** réciproque Init : `TLA.Init(R s) ⇒ V.Init(s)` | `unsat` ✔ |
| **C2** réciproque Next : `[TLA.Next]_x(R s, R t) ⇒ V.Next(s,t)` | `unsat` ✔ |
| **S** cohérence : `V.Init(s) ∧ TLA.Init(R s)` est satisfiable | `unknown` (jamais `unsat`) ✔ |

Les mutants, passés dans la même chaîne, montrent qu'elle détecte bien les erreurs :

| Mutant | O1 | O2 | O3a | O3b | C1 | C2 | S |
|---|---|---|---|---|---|---|---|
| Verus `init`: `x == 1` | ✗ | ✔ | ✗ | ✔ | ✗ | ✔ | `unsat` (incohérence détectée) |
| Verus `incr`: `x + 2` | ✔ | ✗ | ✗ | ✔ | ✔ | ✗ | – |
| Verus `incr` affaibli : `t.x >= s.x` | ✔ | ✗ | ✗ | ✔ | ✔ | ✔ | – |
| TLA+ `Next`: `x' = x + 2` (re-traduit par TLAPS) | ✔ | ✗ | ✗ | ✔ | ✔ | ✗ | – |

✗ désigne un `unknown`. O3b reste valide dans tous les cas, ce qui est attendu : c'est la règle abstraite, elle ne dépend d'aucune définition. Sur le mutant affaibli, C2 reste vrai, ce qui est correct puisque `x' = x+1 ⇒ x' ≥ x`.

## Base de confiance : ce qui vient des outils et ce qui est écrit à la main

| Élément | Origine |
|---|---|
| Sémantique de `init`, `next`, `CState` et `nat` | traduction Verus (inchangée) |
| Sémantique de `Init`, `Next`, `+` et des entiers TLA+ | traduction TLAPS (inchangée) |
| Formule temporelle côté Verus (`init ∧ □next`) | traduction Verus de l'embedding verus-tla (O4) |
| Mapping `R` | **écrit en SMT** (une ligne) |
| Obligations O1 à O4, C1, C2 | **écrites en SMT** |
| Sémantique de `Init ∧ □[Next]_x` côté TLA+ | **écrite en SMT** : sémantique standard de TLA (`σ ⊨ P ∧ □[A]_v` ssi `P(σ₀) ∧ ∀n. [A]_v(σₙ, σₙ₊₁)`). TLAPS ne traduit pas `□` en SMT : son front-end SMT remplace `[][A]_v` par un atome opaque d'ordre supérieur. C'est le seul morceau de sémantique écrit à la main. |
| Extracteurs | syntaxiques (coupe, λ-abstraction, alias) |
| Solveur | z3 4.16.0 |

## Points techniques rencontrés

1. **Deux univers distincts.** TLAPS met tout dans une sorte non typée `Idv`, Verus dans `Poly` avec un prédicat `has_type`. Le mapping `R` passe de l'un à l'autre en utilisant l'injection des entiers propre à TLAPS (`Cast_Int`). Les préfixes de noms ne se recouvrent pas (`smt__…` contre `…!t%…`), donc les deux théories cohabitent sans renommage.
2. **Arithmétique.** Le `+` TLA+ devient `IntPlus : Idv×Idv→Idv`, axiomatisé seulement sur des entiers. Le `nat + 1` de Verus devient `nClip(Add …)`. L'invariant `x ≥ 0`, qui vient de `has_type`, est nécessaire pour éliminer `nClip` (d'où `V.is_state` dans les hypothèses).
3. **Configuration de z3.** Les fichiers de Verus imposent `auto_config false`. Dans ce mode, le prétraitement `solve_eqs` élimine les égalités unitaires et l'e-matching ne se déclenche plus. L'exporteur Verus ajoute donc `smt.solve_eqs false`, ce qui est sans effet sur la correction puisqu'il s'agit d'une simplification.
4. **Triggers temporels.** O3 passe sans aide, grâce au multi-pattern `(sigma n) (sigma (+ n 1))` qui évite une boucle d'instanciation. O4 demande un terme-indice : l'encodage verus-tla des clôtures (`mk_fun`/`%%apply%%`) et de `always` ne s'instancie pas seul au point skolémisé.
5. **Fragilité des noms.** Les symboles Verus dépendent du crate et de numéros internes, par exemple `impl&%4` pour `state_machine!`. Ici, ils sont confinés aux alias de `export_verus.py` et à O4.

## Limites et suites

- **Équivalence complète.** C1 et C2 donnent la réciproque sur l'image de `R`. Il manquerait la surjectivité de `R` sur les états atteignables de TLA+ (`x ∈ Nat`, déjà prouvé par TLAPS dans `Counter.tla`). C'est un but existentiel en SMT, qui demanderait un témoin explicite.
- **VerusSync.** La machine `state_machine!` (module `sm`) a des `init`/`next` opaques. Il faut révéler leur fuel en SMT, avec `(assert (fuel_bool …))`. Ça a été validé dans l'archive, mais ce n'est pas encore branché dans les alias.
- **Vivacité (WF/SF).** L'encodage en traces s'étend (`∀n ∃m≥n`), mais il faut une sémantique SMT de `ENABLED` des deux côtés.
- **Données riches** (ensembles, séquences). Le mapping devra relier `Mem` sur `Idv` aux `Set`/`Seq` de Verus. C'est le vrai coût de recherche au-delà de ce compteur.

## Fichiers et reproduction

```
tla/Counter.tla            spec TLA+ (+ preuve TLAPS de TypeOK)
tla/CounterExport.tla      fait émettre à tlapm la traduction SMT de Init et Next
verus/counter.rs           spec Verus (plain, state_machine!, embedding temporel verus-tla)
verus/tla_defs.rs          defs.rs de anvil-verifier/verus-tla (MIT)
smt/verus_logs/            traductions brutes de Verus (--log-all)
smt/tlaps_logs/            traductions brutes de TLAPS (--debug=tempfiles)
smt/export_verus.py        -> smt/verus_theory.smt2, smt/verus_temporal_theory.smt2
smt/export_tla.py          -> smt/tla_theory.smt2
smt/refinement.smt2        mapping + obligations O1, O2, O3a, O3b, C1, C2, S (écrit à la main)
smt/verus_temporal_link.smt2   obligation O4 (écrit à la main)
smt/check.sh, run.sh       assemblage et exécution
archive/                   première approche (obligations énoncées en TLA+)
```

Pour vérifier seulement, à partir des traductions commitées (python3 et z3 suffisent) :

```bash
SKIP_GEN=1 Z3=/path/to/z3 ./run.sh
```

Pour relancer toute la chaîne depuis les sources :

```bash
VERUS=/path/to/verus TLAPM=/path/to/tlapm Z3=/path/to/z3 ./run.sh
```

Versions utilisées : Verus branche `main` (rustc 1.100.0) avec z3 4.16.0 ; tlapm de ce dépôt (OCaml 4.14 ; backends z3 4.16.0, LS4 et Zenon dans le `PATH`).
