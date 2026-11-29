> **Archive : première approche.** Ici, les obligations de raffinement étaient énoncées en TLA+ (`CounterRefinement.tla`, où la machine Verus est importée comme opérateurs non interprétés) puis traduites par TLAPS. L'approche actuelle, où mapping et obligations sont écrits directement en SMT, est décrite dans `../README.md`. Les chemins de ce dossier ne sont plus maintenus.

# Raffinement Verus → TLA+ par liaison des encodages SMT

Cette étude porte sur un compteur incrémental : `x = 0` au départ, puis `x' = x + 1` à chaque pas, bégaiement autorisé. On cherche à prouver que la spécification Verus raffine la spécification TLA+, non pas en traduisant l'une dans le langage de l'autre, mais en **liant au niveau SMT-LIB** les obligations que produit chaque outil : Verus pour ses fonctions `spec`, TLAPS (tlapm, backend SMT) pour les formules TLA+.

## Résultats

| # | Ce qui est prouvé | Moyen | Résultat |
|---|---|---|---|
| E0 | `Spec => []TypeOK` (TLA+ seul) | TLAPS | 6/6 obligations |
| E0 | Machine VerusSync ≡ machine « plain » ; raffinement temporel transcrit dans l'embedding verus-tla | Verus seul | 3/3 vérifiés |
| **E1** | **O1 : `VInit(s) ⇒ A!Init`** et **O2 : `VNext(s,s') ⇒ A!Next ∨ UNCHANGED VX(s)`**, avec la sémantique de `VInit`, `VNext` et `VX` tirée du SMT de Verus | `link.py` : fusion des encodages Verus et TLAPS, plus un pont | `unsat` (prouvé) dans les deux cas |
| E2 | O1 et O2 contre la machine `state_machine!` (VerusSync) | `link.py` | `unknown` sans `reveal`, `unsat` avec `reveal` du fuel |
| **T1** | **`VSpec ⇒ A!Spec`** (formule temporelle) | TLAPS/PTL (LS4), avec O1 et O2 comme faits | prouvé (10/12 obligations ; les 2 restantes sont O1 et O2, fermées par E1) |
| T2 | `VSpec ⇒ A!Spec` envoyé directement au backend SMT de TLAPS | `BY SMT` | **impossible** : le □ est abstrait en atome opaque d'ordre supérieur et aucun fichier SMT n'est émis |
| **T3** | **`ex ⊨ c_spec ⇒ map(ex) ⊨ Init ∧ □[Next]_x` en une seule requête SMT** | `temporal_link.py` : encodage temporel Verus/verus-tla + sémantique de trace des actions encodées par TLAPS | `unsat` avec un terme-indice ; `unknown` sans indice ; timeout (60 s) avec MBQI |
| Contrôle | Mutants : `init` à `x = 1`, `next` à `+2`, `next` affaibli à `>=` | E1 et T3 | l'obligation cassée, et elle seule, échoue (`unknown`) ; les autres restent `unsat` |

Réponses aux deux questions posées :

1. **Implication des Init et des Next : oui, entièrement automatique.** La seule colle est un pont d'une dizaine de lignes, généré à partir d'une table de correspondance entre symboles.
2. **Formule temporelle : oui, par deux voies.**
   - **Voie recommandée (T1)** : TLAPS réduit le théorème temporel aux obligations O1 et O2 par la règle PTL, puis le linker les ferme. Cette voie passe à l'échelle et réutilise la décomposition standard de TLA.
   - **Voie directe (T3)** : faisable aussi, à condition de donner soi-même au □ sa sémantique de trace sur ℕ, puisque TLAPS ne l'encode pas en SMT. Il faut en plus aider l'instanciation : l'encodage des clôtures Verus (`mk_fun`/`apply`) met l'e-matching en échec sans indice, et MBQI diverge.

## Contenu

```
tla/Counter.tla              spec abstraite TLA+ + preuve TypeOK
tla/CounterRefinement.tla    machine Verus importée comme opérateurs non interprétés
                             (VInit, VNext, VX) ; O1, O2, théorème temporel (PTL)
verus/counter.rs             (A) spec fns « plain », (B) state_machine! VerusSync,
                             (C) raffinement temporel dans l'embedding verus-tla
verus/tla_defs.rs            defs.rs de anvil-verifier/verus-tla (MIT, inchangé)
smt/tlaps_O{1,2}_*.smt       obligations SMT émises par tlapm (--debug=tempfiles)
smt/verus_logs/*.smt2        encodages SMT émis par Verus (--log-all)
smt/link.py                  linker Init/Next (E1, E2)
smt/temporal_link.py         vérification temporelle directe (T3)
run.sh                       reproduction complète (SKIP_GEN=1 : liaison seule)
```

## Spécifications

TLA+ (`Counter.tla`) :

```tla
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
```

Verus (`counter.rs`, module `plain`). Le bégaiement est une transition explicite, car Verus n'a pas de `[N]_v` :

```rust
pub struct CState { pub x: nat }
pub open spec fn init(s: CState) -> bool { s.x == 0 }
pub open spec fn incr(s: CState, t: CState) -> bool { t.x == s.x + 1 }
pub open spec fn stutter(s: CState, t: CState) -> bool { t == s }
pub open spec fn next(s: CState, t: CState) -> bool { incr(s, t) || stutter(s, t) }
```

Le module `sm` écrit la même machine avec `state_machine!` (transitions `increment` et `stutter`). Un lemme Verus montre que ses relations `init`/`next` coïncident avec celles de `plain`.

## Méthode : lier deux encodages SMT

### Côté TLA+ : importer la machine Verus comme paramètres

`CounterRefinement.tla` déclare `CONSTANTS VInit(_), VNext(_,_), VX(_)` et `VARIABLE s`, et instancie le compteur par `A == INSTANCE Counter WITH x <- VX(s)`. `VX` est donc le mapping de raffinement. TLAPS produit alors deux obligations du premier ordre où ces symboles restent libres :

```smt
;; O1 (extrait)  — VInit(s) => A!Init
(not (=> (= (smt__CONSTANT__VInit__ smt__VARIABLE__s__) smt__TLA____Tt__Idv)
         (= (smt__CONSTANT__VX__ smt__VARIABLE__s__) (smt__TLA____Cast__Int 0))))
;; O2 (extrait)  — VNext(s,s') => VX(s') = VX(s)+1 \/ VX(s') = VX(s)
```

Seul, TLAPS échoue sur O1 et O2, ce qui est attendu. Il prouve en revanche le théorème temporel `VSpec => A!Spec` à partir d'elles, par PTL.

### Côté Verus : le contexte de module

Le fichier `t%plain.smt2` contient le prélude Verus, le datatype `CState`, les fonctions `init.?` et `next.?` sur l'univers `Poly`, et leurs axiomes de définition gardés par le fuel. Tout cela précède le premier `(push)`. Le linker prend ce préfixe tel quel.

### Le pont : une extension définitionnelle

`link.py` concatène, dans cet ordre : le contexte Verus, le contexte TLAPS (sorte `Idv`, axiomes `Cast_Int`/`IntPlus`, déclarations), le pont, puis le but nié de TLAPS, **sans le modifier**.

```smt
(declare-fun link%emb (Poly) Idv)      ; une valeur Verus vue comme valeur TLA+
(declare-fun link%einv (Idv) Poly)     ; einv (emb p) = p   => emb injective
is_state(u)  :=  u = emb(einv u) ∧ has_type(einv u, CState)
VInit(u) = TRUE   ⇔  is_state(u) ∧ init.?(einv u)
VNext(u,v) = TRUE ⇔  is_state(u) ∧ is_state(v) ∧ next.?(einv u, einv v)
VX(u)             =  Cast_Int(CState/x(einv u))          ; nat Verus -> Int TLA+
(assert fuel_defaults)
```

**Argument de correction.** Dans l'obligation TLAPS, `VInit`, `VNext` et `VX` sont des paramètres quantifiés universellement (`NEW CONSTANT`). Le pont les instancie par une définition **totale et cohérente**, ce qui suppose `emb` injective, garantie par l'inverse à gauche `einv`. Un `unsat` établit donc l'instance concrète de O1 et O2 pour la machine Verus. Comme TLAPS a prouvé `Refinement` de façon uniforme en ces paramètres à partir de O1 et O2, l'instance concrète du théorème temporel en découle. La base de confiance comprend :

- la correction des deux encodeurs, Verus et TLAPS ;
- z3 ;
- le pont (lisible, environ 10 lignes) ;
- pour T3, la sémantique de trace donnée à `Init ∧ □[N]_v`, qui est la sémantique standard de ce fragment.

### Vérification temporelle directe (T3)

`temporal_link.py` construit une seule requête SMT :

- **Hypothèse** : l'encodage SMT produit *par Verus* de `c_spec().satisfied_by(ex)`, c'est-à-dire `lift_state(init) ∧ always(lift_action(next))` dans verus-tla, où une exécution est une `spec_fn(nat) -> CState`.
- **But** : `tla%Init(τ 0) ∧ ∀i≥0. tla%BoxNext(τ i, τ (i+1))`, avec `τ i = emb(ex.nat_to_state(i))`. `tla%Init` et `tla%BoxNext` sont obtenus par λ-abstraction des conséquents de O1 et O2 sur `s` et `s'`. Ce sont donc les encodages TLAPS de `A!Init` et de `[A!Next]_VX(s)`, et non une transcription manuelle.
- **Skolémisation manuelle** du but nié, avec une constante `i0`.
- **Terme-indice** `link%hint(satisfied_by(lift_action(next), suffix(ex, i0)))`, logiquement vide. Il joue le rôle du `assert forall … by {…}` de la preuve Verus.

## Problèmes d'interopérabilité rencontrés

1. **Univers non typé contre univers « boxé ».** TLAPS met tout dans `Idv` et code les booléens par `= Tt`. Verus utilise `Poly`, avec `has_type` et des datatypes SMT. Le pont `emb`/`einv` suffit à relier les deux, et les préfixes de noms (`smt__…` contre `…!t%…`) ne se recouvrent jamais.
2. **Arithmétique.** Le `+` de TLA+ devient `IntPlus : Idv×Idv→Idv`, qui n'est axiomatisé que sur des arguments `Cast_Int`. Le `nat + 1` de Verus devient `nClip(Add …)`. Le mapping `VX = Cast_Int ∘ x` fait la jonction ; l'invariant `x ≥ 0`, qui vient de `has_type`, est nécessaire pour éliminer `nClip`.
3. **Configuration z3 (piège réel).** Verus lance z3 avec `auto_config false` et `mbqi false`. Dans ce mode, le prétraitement `solve_eqs` élimine les égalités unitaires de TLAPS de la forme `(= (VInit s) Tt)`. Le terme `VInit(s)` disparaît alors de l'e-graphe, le pont n'est jamais instancié et z3 répond `unknown`, même sur un exemple jouet de 10 lignes. Le correctif est `(set-option :smt.solve_eqs false)`.
4. **Fonctions opaques et fuel (VerusSync).** `state_machine!` génère `init`, `init_by`, `next` et `next_by` en `#[verifier::opaque]`, avec un `∃ step` sur un enum `Step`. Leur fuel n'est pas dans `fuel_defaults`. Sans `reveal` (au niveau SMT, `(assert (fuel_bool fuel%…))`), z3 répond `unknown`. Une fois le fuel révélé, les existentiels sont skolémisés sans difficulté.
5. **Déclencheurs dans l'encodage temporel.** Les clôtures Verus (`mk_fun`/`%%apply%%`/`%%lambda%%`) et `always` (`∀ i. satisfied_by(p, suffix(ex,i))`) ne s'instancient pas d'eux-mêmes au point skolémisé. MBQI ne trouve pas non plus en 60 s. Il faut un indice : c'est la principale limite pratique de la voie directe.
6. **Fragilité des noms.** Les symboles Verus dépendent du nom du crate et de numéros d'impl (`CounterSM.impl&%4.next.?`). La table de correspondance du linker est donc spécifique au crate. Un outil sérieux devrait obtenir ces noms par le VIR ou l'AIR de Verus, ou disposer d'un attribut d'export stable.

## Limites et pistes

- **Intégration à tlapm.** Aujourd'hui, tlapm signale O1 et O2 comme échouées : la preuve est complète *modulo* un certificat externe (`run.sh`). La suite naturelle dans ce dépôt serait un backend ou un pragma (`BY Verus "crate::plain"`) qui appelle le linker. La logique existe déjà dans `link.py`.
- **Vivacité.** Ce cas n'a pas été traité. Raffiner `WF_x(Next)` exige de raisonner sur `ENABLED`. Côté TLAPS, cela passe par la réécriture d'`ENABLED` puis PTL ; côté Verus, par `enabled`, qui est un `∃` sur les états dans verus-tla. Dans la voie directe, il faut en plus gérer l'alternance `∀i ∃j≥i`. C'est faisable par skolémisation, mais le besoin d'indices augmente.
- **Données riches.** Avec plusieurs variables, des ensembles ou des séquences, le pont doit relier `Mem` sur `Idv` aux `Set`/`Seq` de Verus, par exemple `Mem(emb a, emb S) ⇔ S.contains(a)`. C'est là que se situe le vrai coût de recherche, au-delà de ce compteur.
- **Non-vacuité.** Elle n'est vérifiée que faiblement : sans le but, le contexte fusionné donne `unknown` (pas de contradiction trouvée). Les mutants apportent une preuve plus forte que la liaison ne prouve pas « tout ».

## Reproduction

Versions utilisées :

- Verus, branche `main` (rustc 1.100.0), avec z3 4.16.0 ;
- tlapm de ce dépôt, compilé avec OCaml 4.14 ; backends z3 4.16.0, LS4 1.0 et Zenon ;
- verus-tla, branche `main`.

```bash
SKIP_GEN=1 Z3=/path/to/z3 ./run.sh       # liaison seule, à partir des fichiers SMT commités
```

```bash
VERUS=/path/to/verus TLAPM=/path/to/tlapm Z3=/path/to/z3 ./run.sh   # chaîne complète
```

Remarque : `run.sh` appelle `tlapm` avec `-I ../../../library` pour `TLAPS.tla`, et les backends (`zenon`, `ls4`, `z3`) doivent être dans le `PATH`.
