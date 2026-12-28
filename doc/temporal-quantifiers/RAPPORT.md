# Quantificateurs temporels `\EE` / `\AA` dans tlapm : rapport d'exploration

> **Ce document est le rapport de la phase d'exploration, daté du 25 décembre 2026.** Le rapport sur la version actuelle, qui le remplace, est dans [`rapport/README.md`](rapport/README.md). Le texte qui suit est conservé tel qu'il a été écrit.

Branche `claude/temporal-exists-exploration`, basée sur `tlaplus/tlapm` main `342a7440` (18 décembre 2026). Dernier commit de code mesuré : `512d7e65` ; les commits suivants n'ajoutent que de la documentation.
Date du rapport : 25 décembre 2026.

> **L'implémentation décrite ici a été remplacée.** Ce rapport garde ses mesures, faites sur le commit indiqué. Depuis :
> - les règles sont décidées par un vérificateur écrit et prouvé correct en Isabelle/HOL, puis exporté en OCaml (`verified/temporal_quantifiers/README.md`) ;
> - les pragmas `EEHistory`, `EEClock`, `EEPace` et `EEProphecy` n'existent plus : ce sont des théorèmes de la bibliothèque (modules `library/Aux*.tla`), prouvés à partir des quatre règles et de deux formules, `EETrace` et `EEInsert` ;
> - les exemples ont été réorganisés et complétés (`examples/temporal_quantifiers/README.md`).

Convention de lecture. **[mesuré]** : résultat d'une exécution faite pendant ce travail, rejouable avec les commandes de l'annexe B. **[lu]** : constat tiré du code ou d'un texte. **[argument]** : raisonnement à la main, non vérifié par une machine. « Amont » désigne le binaire tlapm construit sur `342a7440` sans modification, avec sa propre bibliothèque.

Termes employés dans tout le rapport :

- **trou** : cause qui permet à tlapm de prouver un théorème faux ;
- **entrée légale** : module accepté par SANY, l'analyseur de référence de TLA+ ; tlapm utilise par défaut un autre parseur, plus permissif ;
- **règle** : l'une des huit règles de déduction ajoutées pour `\EE` et `\AA` ;
- **coalescing** : remplacement, avant l'appel d'un backend, d'une sous-formule qu'il ne comprend pas par un symbole opaque ;
- **opérateur leibnizien** : opérateur dont la valeur ne dépend que de la valeur de son argument ; `F(u) == u'` ne l'est pas ;
- **fermeture machine** d'une paire (sûreté S, vivacité L) : tout comportement fini permis par S se prolonge en un comportement qui satisfait S et L.

## 1. Réponses aux quatre questions

**L'intégration de `\EE` est-elle possible sans ré-architecture ?** Oui. La syntaxe, l'AST (`Tquant`), les deux parseurs et les niveaux existaient déjà. Les règles de déduction entrent comme des pragmas vérifiés par un module OCaml unique, sur le modèle de `ENABLEDrules` ; aucun backend n'apprend quoi que ce soit sur `\EE`. En revanche le travail ne se limite pas aux règles : 2731 des 6247 lignes ajoutées dans `src/` et `library/` se trouvent hors du vérificateur de règles et de sa documentation. Elles réparent des briques amont sur lesquelles les règles s'appuient et qui prouvaient des théorèmes faux.

**L'usage pratique permet-il de prouver de vraies propriétés ?** Oui pour les cas visés. 27 modules (2 754 obligations) sont prouvés intégralement, avec les deux parseurs, sans étape `OMITTED` : raffinement avec variable d'historique et récupération de propriétés, raffinement entre spécifications à variables cachées (`Spec == \EE q : Inner(q)!Spec`), fermeture machine (dans les deux sens, avec équité faible et forte, et cinq preuves de non-fermeture), variable de prophétie simple, variable de bégaiement **[mesuré]**. Le coût est élevé : de 10 à 287 obligations par module, dont une part importante d'étapes de liaison imposées par l'outil (section 6). Un cas reste hors de portée : les tableaux de prophéties sur un ensemble quelconque.

**L'implémentation est-elle saine ?** Je ne peux pas l'affirmer, et la série des audits incite à penser qu'il reste des trous. Ce qui est établi **[mesuré]** : la suite de soundness contient 447 théorèmes faux ; la branche les refuse tous sauf un, déjà connu de l'amont et étranger à `\EE`. L'amont en prouve 138 sur les 303 qui n'utilisent pas les nouveaux pragmas. Ce qui ne l'est pas : chaque audit adverse a encore trouvé des théorèmes faux prouvables avec une entrée légale, et les trois derniers ont chacun produit un `THEOREM FALSE` (section 5). Les trois derniers audits n'ont trouvé aucun défaut dans les règles elles-mêmes : ceux qu'ils ont trouvés sont dans la chaîne que tlapm applique autour d'elles, surtout l'instanciation de modules, et quelques-uns ont été introduits par les correctifs de ce travail. Le vérificateur de règles (environ 3 000 lignes) est du code de confiance ; ses arguments de correction sont des preuves sur papier.

**Le bagage théorique existant suffit-il ?** Pour la sémantique, oui. Pour les règles, non : les articles récents de Lamport et Merz donnent les constructions (historique, prophétie, bégaiement) sans preuve de correction, celles d'Abadi et Lamport (1991) sont prouvées mais sous une autre forme, et les conditions des premiers prises à la lettre sont insuffisantes pour un outil utilisé de façon adverse (section 3). Il a fallu concevoir les conditions de bord, une règle de bégaiement et une formulation de la fermeture ; rien de cela n'est mécanisé.

**Lecture pour l'amont.** Les correctifs de soundness sont intégrables un par un et utiles sans `\EE`. Les règles elles-mêmes ne le sont pas en l'état : une contribution de cette taille doit être précédée d'une discussion ouverte par un humain, et le mainteneur spécialiste de la sémantique demande pour ce type d'ajout une justification mécanisée (section 7).

## 2. Périmètre et méthode

Le travail a été découpé en six phases : environnement, étude (cinq notes de théorie, sept notes sur le code et sur les tickets amont), conception (revue sémantique et revue d'usage avant d'écrire du code), implémentation en trois lots (A : atomes et séquents ; B : frontal ; C : règles), audits adverses suivis chacun d'un correctif numéroté (1a, 1b, 2, 3a, 3b, 4), expérimentations. Un audit adverse consiste à confier l'arbre figé à des agents indépendants chargés de prouver un théorème faux. Les deux lots qui modifient les briques amont (A et B) ont été relus par un relecteur indépendant, qui les a rejetés tous les deux à la première lecture ; le lot des règles (C) a été couvert par la revue sémantique, puis par les audits.

| Objet | Taille **[mesuré]** |
|---|---|
| Diff contre `342a7440`, hors `doc/temporal-quantifiers` | 533 fichiers, +20010 / −579 |
| dont `src/` et `library/` | 37 fichiers, +6247 / −556 |
| dont `src/expr/e_tquant.ml` (vérificateur des règles) | 3097 lignes |
| dont tests | 445 fichiers, +9113 / −23 |
| Commits (hors merges) | 129 |
| Tests de soundness (`*_stest.tla`, un théorème faux par fichier) | 447 (149 en amont) |
| Tests de `test/fast` | 259 (170 en amont) |

État des suites sur le commit final **[mesuré]** :

| Suite | Parseur par défaut | `--parser sany` |
|---|---|---|
| `test/fast` | 259/259 | 259/259 |
| `test/soundness_tests`, théorèmes faux | 447 cas conformes | 447 cas conformes, dont 55 rejetés dès l'analyse, comme marqué |
| `test/soundness_tests`, tests de rejet | 28/28 | 28/28 |
| Contrôle « échoue au bon endroit pour la bonne raison » (tests des règles) | 136/136 | non exécuté |

« Conforme » veut dire que le théorème faux n'est pas prouvé, à une exception près au moment de cette mesure : `trailing_identifier`, un défaut du parseur par défaut. Il est corrigé depuis : un identificateur de trop est maintenant une erreur de syntaxe. La suite amont marquait dix théorèmes faux « bug connu, toujours prouvé » ; aucun ne l'est plus **[mesuré]**. Les 35 marques équivalentes de `test/fast` sont inchangées.

## 3. Théorie : la sémantique est fixée, les règles ne sont pas dans les textes

Cette section répond à la question du bagage théorique : elle sépare ce que les textes de Lamport donnent, ce qu'il a fallu leur ajouter pour qu'un prouveur puisse s'en servir, et ce qui manque encore.

### 3.1 Sémantique retenue

σ satisfait `\EE x : F` si et seulement s'il existe ρ équivalent à σ au bégaiement près et τ égal à ρ hors de `x` tels que τ satisfait F (*The Temporal Logic of Actions*, équation 49). La définition de *Specifying Systems* page 316 est fausse et a été corrigée par l'erratum de 2016 **[lu]**. `\AA x : F` est `~ \EE x : ~F`. Cette définition n'a de sens que si F est invariante par bégaiement ; les deux parseurs acceptent des corps qui ne le sont pas, et le vérificateur les refuse.

### 3.2 Ce que les textes fournissent

| Source | Apport | Limite pour un prouveur |
|---|---|---|
| TLA, figure 9 : règles E1 (introduction par une fonction d'état) et E2 (élimination) | Les deux règles de base | Incomplètes : elles ne produisent ni historique, ni prophétie, ni bégaiement **[argument]** |
| *The Existence of Refinement Mappings* (Abadi, Lamport, 1991) | Correction des variables d'historique et de prophétie (propositions 4 et 5) et théorème de complétude, prouvés sur papier | Énoncés sur des machines à états, sans `\EE` ; prophéties « à rebours », limitées à un nombre fini de prédictions par état, différentes de celles des articles récents |
| *Auxiliary Variables in TLA+* (Lamport, Merz, 2017) | Les trois familles de variables auxiliaires | Aucune preuve de correction (« We hope that a future paper will […] contain soundness and completeness proofs », p. 3). Cinq conditions manquantes dans le texte, dont quatre confirmées par TLC : `Pi # {}`, domaine fonction des variables, absence de prime dans la valeur initiale, invariant de la partie sûreté **[mesuré]** |
| *Prophecy Made Simple* (Lamport, Merz, 2020) | Prophétie à une prédiction, suites, ensembles | Argument sémantique uniquement ; aucune équivalence `\EE` vérifiée par un outil |
| Discussion du groupe TLA+ sur la fermeture machine | Formulation avec `\EE` | La formule écrite ne définit pas la fermeture ; contre-exemple dans la note T5 **[argument]** |

### 3.3 Ce qu'il a fallu ajouter

1. **Conditions de bord de l'élimination.** `EEElim` et `AAIntro` ne sont correctes que si le but et toutes les hypothèses non démontrées du contexte sont invariants par bégaiement. Le niveau calculé par tlapm est trop permissif pour en décider ; le vérificateur a sa propre fonction de niveau, stricte, appliquée aux formules entièrement dépliées.
2. **Provenance des faits.** La correction de l'élimination est une propriété de l'arbre de preuve entier : un fait démontré reste vrai sur la variante du comportement, une hypothèse non. Chaque fait porte donc une marque d'origine.
3. **Une règle de bégaiement.** Toutes les règles hors `EEPace` sont valides pour une lecture de `\EE` qui n'insère jamais de pas ; aucune combinaison ne peut donc prouver un raffinement qui a besoin de pas supplémentaires **[argument]**. `EEPace` comble ce manque avec un axiome sans prémisse.
4. **Une formulation de la fermeture adaptée à un prouveur**, par variable de coupe (section 6.2). Son équivalence avec la fermeture sémantique est un argument à la main.

### 3.4 Ce qui manque encore

- Une preuve mécanisée de la correction des huit règles. Elle supposerait une formalisation de la sémantique de TLA avec bégaiement, que l'objet logique Isabelle/TLA+ de TLAPS ne contient pas.
- La lecture sémantique d'une hypothèse `ASSUME NEW VARIABLE x, F PROVE G` et des paramètres `STATE` / `ACTION` : le travail adopte la lecture point par point et la lecture par instance de substitution ; ce choix n'est écrit nulle part dans la littérature.
- Une règle pour les tableaux de prophéties sur un ensemble quelconque et pour les structures générales de l'article de 2017.
- Un résultat de complétude pour ce jeu de règles ; ceux de la littérature portent sur les constructions, pas sur ces règles.

Conséquence : la théorie suffit pour implémenter et pour argumenter, pas pour certifier. Le premier point est celui que les mainteneurs demanderont.

## 4. Ce qui a été construit : huit règles, et surtout des réparations

Cette section décrit les modifications, pour estimer leur coût de relecture et leur découpage.

### 4.1 Huit règles, vérifiées et non crues

Chaque règle est un pragma de `library/TLAPS.tla` cité dans un `BY`. Le vérificateur (`src/expr/e_tquant.ml`) reçoit l'obligation complète, décide, et répond « prouvé » ou « non tenté » avec la raison du refus. Un pragma de règle ne se combine avec aucune autre méthode, et son résultat n'est jamais mis en cache.

| Pragma | Ce que la règle établit | Conditions principales |
|---|---|---|
| `EEIntro` | `\EE x : F` à partir de `F(v)` pour une variable `v`, ou d'un lemme `ASSUME NEW VARIABLE x PROVE … /\ [](x = t) => F(x)` pour une fonction d'état `t` | `v` absente de la formule quantifiée, y compris à travers les définitions ; `t` de niveau état |
| `EEElim` | un but `G` à partir de `\EE x : F` et d'un lemme `ASSUME NEW VARIABLE x PROVE F(x) => G` | but et contexte invariants par bégaiement ; lemme démontré |
| `AAIntro`, `AAElim` | généralisation et instanciation par une variable | duales des précédentes |
| `EEHistory` | `\EE h : (h = f) /\ [][h' = g]_<<h, v>>` | `h'` absent de `g` ; niveaux |
| `EEClock` | une horloge booléenne qui bascule infiniment souvent | forme exacte |
| `EEPace` | une horloge qui bascule à chaque pas, `v` ne changeant qu'un pas sur deux | forme exacte ; `t` absent de `v` |
| `EEProphecy` | une prédiction gardée : `Pi # {} /\ [][C => \E i \in Pi : P]_v => \EE p : …` | `Pi` constant ; `i` hors de toute position primée |

Deux règles sont proposées et non implémentées : `EEStutter` (nombre de pas de bégaiement dépendant de l'état) et `EEProphecyArray` (tableau de prédictions). Leurs énoncés et arguments sont dans `exploration/experiments/prophecy-stuttering.md`.

### 4.2 Les briques amont qu'il a fallu réparer

| Brique | Défaut | Traitement |
|---|---|---|
| Coalescing (`coalesce.ml`) : abstraction des sous-formules temporelles en atomes | Clés fondées sur le texte imprimé : captures (#310), ordre des arguments (#376), variables liées (#197) | Réécrit : clés structurelles, indices de De Bruijn, constantes en trous |
| Séquents imbriqués dans PTL et dans les backends du premier ordre | Une hypothèse `ASSUME NEW VARIABLE …` en position positive était mal traduite ; `x'` libre côté Zenon et Isabelle | Polarité dans `pltl.ml` ; liaison de `x#prime` ; instanciation par nom avec critère de position |
| `LevelComparison`, substitutivité, égalité d'expressions, labels | Comparaison par nom ; `Tquant` non traité ; bras de `CASE` | Corrigés (lot B) |
| Empreintes | Deux obligations différentes pouvaient partager une empreinte (genre et position d'une déclaration) | Empreinte étendue ; numéro magique changé |
| Temps des faits (`Always` / `Now`) | Théorème cité dans sa propre preuve ; hypothèse d'un module constant instancié ; drapeaux non recalculés après `INSTANCE` ; définition d'un `DEFINE … INSTANCE` | Corrigés (correctifs 1b et 3a) |
| `INSTANCE` | Contrôle de niveau des substitutions absent du parseur par défaut (#213) ; décalage d'indice avec un théorème nommé (#385) | Corrigés |
| `ENABLED` et `\cdot` d'un module instancié | Forme interne liée à une définition factice de `TLAPS.tla` dès deux niveaux d'`INSTANCE` ; paramètre ou forme déjà réécrite mal traités sous un prime | Forme interne réservée (correctif 2), puis sens précis donné à cette forme, `\E v : ENABLED B`, respecté par tout ce qui la produit ou la lit (correctif 3b) |
| Commutation des primes, de `[]` et de `<>` (`action.ml`, `coalesce.ml`) | Prime distribué sur les arguments d'un opérateur non leibnizien ; paramètre de `LAMBDA` tenu pour une constante | Corrigés (correctif 4), y compris pour un opérateur passé par son nom et dans `ENABLEDrewrites` |
| Opérateur substitué à une constante d'opérateur | Aucun contrôle qu'il est leibnizien ; le contrôle ajouté ne voyait pas à travers un `LET` | Corrigés (correctifs 1b et 4) |
| Fonction définie par un `LET` dans un module instancié | Ses variables libres glissent vers la déclaration suivante | Corrigé (correctif 4) |

Le détail par lot est dans `exploration/impl/` : `wpA-report.md` (atomes et séquents), `wpB-report.md` (frontal), `wpC-report.md` (règles), `fix1a`, `fix1b`, `fix2`, `fix3a`, `fix3b`. Le correctif 4 répond au tour 3 et à sa relecture ; ses sept commits (`a2839402` à `512d7e65`) et leurs tests en tiennent lieu de rapport.

## 5. Soundness : les règles tiennent, la chaîne qui les entoure cède encore

Cette section donne de quoi juger la confiance à accorder à une preuve faite avec la branche.

### 5.1 Les audits ne convergent pas encore vers zéro

Chaque ligne compte des causes distinctes, pas des modules. « Légal » : le module est accepté par SANY.

| Audit | Arbre | Volume **[mesuré]** | Causes de théorèmes faux, entrée légale | Causes supplémentaires, parseur par défaut seul |
|---|---|---|---|---|
| Relecture des lots A et B | lots isolés | 2 relectures | 4 | 0 |
| Tour 1, quatre attaquants | `9787252b` | environ 1 640 attaques | 2 | 2 |
| Expérience « variables cachées » | `b0d34764` | preuves réelles | 1 (contradiction complète) | 0 |
| Tour 2, quatre attaquants | `7251840d` | 309 attaques ciblées, 4 006 mutants de preuves, 6 000 séquents et 114 preuves aléatoires | 3 | 4 (dont un `THEOREM FALSE` avec `EEClock` et `EEElim`) |
| Tour 3, deux attaquants | `13e7795b` | environ 260 exécutions de modules écrits à la main, plus des batteries générées | 5 (dont deux `THEOREM FALSE` sans aucune règle `\EE`) | 0 |
| Relecture des correctifs du tour 3, un relecteur | `a75d712b` | environ 66 exécutions | 2 (dont un `THEOREM FALSE`, sans règle `\EE`) | 1 |

Toutes ces causes sont corrigées et chacune a au moins un test. Les corrections de la dernière ligne n'ont pas été relues par un tiers. Leur répartition compte plus que leur nombre :

- **Dans le vérificateur de règles** : une cause atteignable avec une entrée légale (il dépliait la forme interne d'`ENABLED` en `FALSE`), trouvée par une expérience et non par un audit, et une fonction de niveau trop permissive, atteignable seulement par un `INSTANCE` illégal. Les audits suivants n'y ont rien trouvé. Les 4 006 mutants des preuves d'expérience n'ont donné aucun faux survivant ; ce verdict repose sur l'examen à la main de 441 survivants **[argument]**.
- **Dans les briques amont** : la grande majorité. Beaucoup donnent un théorème faux à l'amont sans `\EE`. Le cas le plus simple : `THEOREM FALSE` en dix obligations, par un opérateur `LET t == u IN …` passé à un module constant.
- **Introduites ou rendues atteignables par ce travail** : quatre. Un critère de l'instanciation PTL était incorrect avec les résultats stockés, faute de figurer dans l'empreinte. Le correctif 2 a rendu `ExpandENABLED` opérant à travers deux `INSTANCE` et exposé une forme fausse que l'amont ne dépliait pas. Le correctif 3b a rendu instanciables des modules que l'amont refusait par un arrêt brutal, et instanciait mal `WF` et `SF` dans certaines définitions : `THEOREM FALSE`. Il a aussi étendu aux instances un défaut des `LAMBDA`. Aucune n'a été trouvée par les tests de l'auteur du correctif ; un autre agent ou l'audit suivant les a trouvées.

La troisième catégorie est la leçon principale : dans ce code, un correctif de plusieurs centaines de lignes ouvre des trous, et les tests de son auteur ne les voient pas.

### 5.2 Comparaison avec l'amont

Des 447 théorèmes faux de la suite finale, 144 utilisent les nouveaux pragmas et ne peuvent pas être soumis à l'amont. Sur les 303 autres, l'amont en prouve intégralement 138 **[mesuré]** ; 106 d'entre eux sont acceptés par SANY. Cette suite a été construite à partir de défauts trouvés : le rapport mesure la couverture des correctifs, pas la fréquence des erreurs de l'amont en usage courant.

Dans l'autre sens, 24 exemples de preuve du dépôt amont ont été rejoués sur le commit final **[mesuré]**. Vingt sont prouvés intégralement, comme en amont ; quatre d'entre eux avaient d'abord dépassé des délais sur une machine chargée, puis ont été prouvés une fois lancés seuls. Les quatre autres ont des échecs dans les deux versions, au plus aussi nombreux sur la branche : `AtomicBakery` 6 sur 108 (amont 6), `Bakery` 4 sur 76 (amont 6), `VoteProof` 8 sur 788 (amont 9), `BPConProof` 1 sur 1 177 (amont 10). Ces nombres varient d'une exécution à l'autre, car ils tiennent surtout à des délais dépassés ; ils ne montrent pas que la branche prouve mieux.

### 5.3 Base de confiance et risques résiduels

1. **Le vérificateur de règles est du code de confiance.** L'option `-C` (vérification par Isabelle) ne couvre pas les étapes de règle.
2. **La correction des règles repose sur des arguments à la main** : revue sémantique `exploration/review/R1-semantics.md`, plus les arguments joints à chaque correctif.
3. **tlapm n'a pas de noyau.** La correction d'une preuve dépend de toute la chaîne : parseur, élaboration, `INSTANCE`, temps, coalescing, backends. Une règle sur `\EE` hérite de chaque défaut de cette chaîne, et les rend plus rentables : elle permet de transporter un fait d'une variable à une autre.
4. **Zones non auditées** : backends non installés (Zipperposition, SPASS, cvc5, veriT) ; options `-C`, `--stretch`, `--safefp` ; opérateurs récursifs ; `-+->` ; `INSTANCE` dans un `LET` avec SANY ; serveur LSP.
5. **Refus qui protègent sans être justifiés plus finement** : la comparaison des niveaux et les formes internes d'`ENABLED` contenant un prime sont refusées par prudence.
6. **Tendance.** Les audits ne trouvent plus rien dans les règles, mais trouvent toujours autant dans la chaîne amont, en particulier dans `INSTANCE`, `ENABLED` et les `LAMBDA`. Il est prudent de supposer qu'un audit supplémentaire en trouverait encore.

Conséquence : la branche convient à l'expérimentation et à la recherche de preuves. Un théorème prouvé avec elle, surtout s'il passe par `INSTANCE` et `ENABLED`, ne vaut pas certification ; la même réserve vaut pour l'amont.

## 6. Usage pratique : quatre familles de preuves complètes, au prix de nombreuses étapes de liaison

Cette section montre ce que les règles permettent de prouver, puis ce que cela coûte à l'utilisateur.

Les modules sont dans `examples/temporal_quantifiers/`. Tous les nombres sont des comptes d'obligations de tlapm, mesurés sur le commit final avec les deux parseurs.

### 6.1 Variable d'historique et récupération de propriétés

| Module | Résultat | Obligations |
|---|---|---|
| `MinMaxRefine` | `Spec2 => \EE y : Spec1` par variable d'historique (exemple de l'article de 2017) | 287 |
| `MinMaxProps` | une propriété de sûreté et une de vivacité transférées du haut vers le bas | 102 |
| `QueueLog`, `QueueProps` | file vers journal : aucun mapping de raffinement n'existe sans historique | 98, 83 |

Transférer une propriété déjà prouvée coûte six lignes et une étape de règle.

### 6.2 Fermeture machine

    Cut(b)  == b = TRUE /\ [][b = TRUE /\ b' = FALSE]_b /\ <>(b = FALSE)
    CL_F(x) == \AA b : Cut(b) => \EE y : F(y) /\ [](b => y = x)

Onze modules prouvés, 1096 obligations : `S <=> CL_S` pour un compteur ; fermeture machine avec équité faible, avec équité forte, avec deux actions ; trois théorèmes génériques instanciés trois fois ; cinq preuves de non-fermeture, dont l'exemple (8.40) de *Specifying Systems*. Le témoin de `\EE y` après la coupe n'est pas une fonction d'état : il faut une variable d'historique pilotée par une horloge.

### 6.3 Prophétie et bégaiement

| Module | Résultat | Obligations |
|---|---|---|
| `SendIntP` | `Spec <=> \EE z : I2(z)!Spec` (*Prophecy Made Simple*) | 82 |
| `LossyBatch` | une prédiction à valeur fonction | 44 |
| `SendSetUndoEE` | ensemble de prédictions sur un ensemble fini, par récurrence | 211 |
| `StutterPace`, `HourEE` | compteur de bégaiement ; `Hour => \EE m : HourMin` | 71, 47 |
| `SendSetUndoGeneral` | même théorème pour un ensemble quelconque | 17, dont **une étape `OMITTED`** (règle `EEProphecyArray` non implémentée) |

### 6.4 Variables cachées, forme canonique de *Specifying Systems*

`Inner(q) == INSTANCE InnerFIFO` puis `Spec == \EE q : Inner(q)!Spec`. Prouvés : un tampon à deux étages implémente la FIFO cachée (`RefineFIFO`, 103), les deux côtés cachés (`TwoStageFIFO`, 110), un anneau implémente le tampon (`RingTwoStage`, 194), composition par PTL seul (`Chain`), conséquences visibles (`Visible`).

### 6.5 Ce que cela coûte à l'utilisateur

Les obstacles rencontrés ne tiennent pas aux règles mais à l'outil :

- l'équité d'un module instancié est opaque : il faut définir la formule d'équité et son `ENABLED` dans le module interne ;
- PTL compare des atomes : `a # b` et `~(a = b)` diffèrent, de même qu'une conjonction et la liste à puces équivalente ;
- un lemme `ASSUME NEW VARIABLE h` n'est utilisé par PTL que pour une variable de même nom ;
- `NEW N \in Nat` fait perdre la nécessitation (#338) ;
- citer un théorème d'une instance paramétrée oblige à reprouver l'instance, ce qui échoue en général ;
- les quantificateurs imbriqués s'éliminent un par un, et il n'existe pas de règle de monotonie ;
- plusieurs arrêts brutaux de tlapm sur des entrées légales, par exemple citer un théorème d'une instance paramétrée dont le module a un `ASSUME` ;
- un théorème d'instance paramétrée avec un `ASSUME` imbriqué, utilisé pour des constantes, ne passe plus par PTL : c'est une perte due au correctif 3a.

Les contrôles négatifs (variantes fausses des théorèmes, modules `Neg*`) échouent tous **[mesuré]**.

Conséquence : l'usage est réaliste pour des spécifications de la taille des exemples de *Specifying Systems*. Pour aller plus loin, l'effort utile porte sur l'outil (équité des instances, théorèmes d'instances paramétrées, atomes PTL) avant de porter sur de nouvelles règles, `EEProphecyArray` mise à part.

## 7. Intégration en amont : possible par morceaux, incertaine pour les règles

Cette section évalue l'accessibilité des modifications pour le projet amont et propose un ordre.

### 7.1 Ce que disent le projet et ses mainteneurs **[lu]**

- `CONTRIBUTING.md` : « If you open a massive pull request (PR) out of nowhere it is very unlikely to be merged » ; discussion préalable, changements chirurgicaux, tests dans une PR séparée.
- Aucun ticket ni PR ne porte sur `\EE`, `\AA`, les variables auxiliaires ou la fermeture machine. Il n'existe pas de position connue des mainteneurs.
- Les petits correctifs de soundness sont fusionnés en quelques jours ; les grandes fonctionnalités en mois ou en années (`ENABLED` et `\cdot` : de 2020 à 2026).
- Le brouillon de politique sur les contributions assistées par IA (PR 264, non fusionné) demande que le premier contact soit fait par un humain et que le modèle soit déclaré.
- Stephan Merz demande, pour les ajouts critiques, une justification du type preuve Isabelle/TLA+, et préfère que l'utilisateur indique explicitement ce qui doit être déplié. Le vérificateur de règles fait l'inverse sur ce second point : il déplie tout, par sécurité.
- Le parseur SANY doit devenir le parseur par défaut ; plusieurs défauts trouvés ici n'existent qu'avec le parseur historique.

### 7.2 Découpage proposé

| Étape | Contenu | Acceptabilité estimée |
|---|---|---|
| 1 | Tickets, un par défaut de soundness amont trouvé ici, chacun avec son reproducteur minimal (annexe C) | Élevée : c'est le mode de travail actuel du projet |
| 2 | Correctifs isolés, un défaut par PR, tests d'abord : temps des noms cités, drapeaux après `INSTANCE`, contrôle de niveau #213 et opérateurs leibniziens, #385, fonctions de `LET`, commutation des primes, empreintes | Élevée pour les petits ; chacun est utile sans `\EE` |
| 2 bis | Forme interne d'`ENABLED` après `INSTANCE` | Moyenne : environ 900 lignes dans `e_action.ml` |
| 3 | Réécriture du coalescing et traitement des séquents imbriqués (#310, #376, #197) | Moyenne : gros diff sur un point sensible, mais demande existante et tests déjà écrits (PR 354) |
| 4 | Ticket ou RFC sur les règles `\EE`, ouvert par un humain, avec ce rapport et les exemples | Indéterminée |
| 5 | Les règles, derrière une option ou sur une branche expérimentale (#362 évoque cette séparation) | Faible sans justification mécanisée ; à instruire à l'étape 4 |

### 7.3 Obstacles propres à ce travail

- Le code a été produit par des agents en trois jours. Il est testé et audité par d'autres agents, pas relu par un humain. Les 3 000 lignes du vérificateur demandent une relecture experte avant toute proposition.
- Les correctifs se recouvrent : les extraire en PR indépendantes est un travail de découpe, pas une simple série de `cherry-pick`.
- Certains refus ajoutés vont au-delà de ce que la sémantique impose (par exemple une étiquette à l'intérieur d'un `ENABLED` instancié, ou un `WF` instancié dont l'action reçoit un argument primé) ; l'amont peut préférer une autre réponse.

## 8. Ce que ce travail ne permet pas de conclure

- Que la branche est saine. Elle refuse des théorèmes faux que l'amont prouve, et elle ajoute une surface d'attaque.
- Que les règles suffisent pour des spécifications de taille industrielle : le plus gros module prouvé a 287 obligations.
- Que les mainteneurs accepteraient l'approche : aucun contact n'a été pris, puisque leur projet de politique réserve le premier contact à un humain.

## Annexe A. Emplacement des documents

| Chemin | Contenu |
|---|---|
| `doc/temporal-quantifiers/RAPPORT.md` | ce rapport |
| `doc/temporal-quantifiers/exploration/notes/` | T1–T5 (théorie), C1–C7 (code et tickets amont), journal d'intégration |
| `doc/temporal-quantifiers/exploration/design/`, `review/` | conception, revue sémantique, revue d'usage |
| `doc/temporal-quantifiers/exploration/impl/` | un rapport par lot et par correctif |
| `doc/temporal-quantifiers/exploration/redteam/`, `redteam2/`, `redteam3/`, `redteam4/` | rapports des audits |
| `doc/temporal-quantifiers/exploration/experiments/` | rapports des quatre expériences |
| `examples/temporal_quantifiers/` | les preuves |
| `library/TLAPS.tla` | documentation des règles pour l'utilisateur |
| `test/soundness_tests/`, `test/fast/temporal_quant/` | tests |

## Annexe B. Rejouer les mesures

    # suites (parseur par défaut, puis SANY)
    cd test && ./TOOLS/do_tests fast && ./TOOLS/do_soundness_tests soundness_tests
    TLAPM_PARSER_BACKEND=sany ./TOOLS/do_tests fast
    TLAPM_PARSER_BACKEND=sany ./TOOLS/do_soundness_tests soundness_tests
    # contrôle des raisons d'échec
    cd soundness_tests && ./tquant_check_reasons.sh "tlapm -I ../../library"
    # un exemple
    tlapm --cleanfp examples/temporal_quantifiers/machine_closure/CounterMC.tla

La comparaison avec l'amont lance chaque `*_stest.tla` avec le binaire construit sur `342a7440` et sa bibliothèque, et compte les fichiers pour lesquels la sortie contient « All N obligations proved ».

## Annexe C. Défauts de l'amont trouvés pendant ce travail

Chaque ligne est mesurée : le nombre est celui des théorèmes faux de la suite finale que le binaire amont prouve intégralement. 32 des 138 exigent le parseur par défaut, parce que SANY rejette le module. « Aucun trouvé » : aucun ticket dans le relevé des 385 tickets et PR fait le 23 décembre 2026.

| Défaut | Théorèmes faux de la suite prouvés par l'amont | Ticket amont | Fichiers (`*_stest.tla`) |
|---|---|---|---|
| Drapeau temporel des hypothèses imbriquées non recalculé après `INSTANCE` | 24 | aucun trouvé | `instance_time*` |
| Coalescing : une formule abstraite ne distingue pas une variable liée d'une constante ou variable de même nom | 20 | #310 (ouvert) | `coalesce_capture*`, `issue310*` |
| Hypothèse `ASSUME NEW …` imbriquée : déclaration perdue ou `x'` laissé libre (PTL, SMT, Zenon, Isabelle) | 17 | aucun trouvé | `nested_sequent*` |
| `ENABLED` ou `\cdot` d'un module instancié : prime perdu, paramètre laissé libre | 14 | aucun trouvé | `instance_enabled*`, `instance_cdot*`, `instance_parameter*`, `instance_fairness*` |
| Paramètre de `LAMBDA` ou argument opérateur tenu pour constant : coalescing, commutation de `[]` et `<>`, `ENABLEDrewrites` | 9 | aucun trouvé | `lambda_parameter*`, `operator_argument*`, `enabledrewrites_lambda*` |
| Définition créée par `INSTANCE` dans une preuve, tenue pour constante | 8 | aucun trouvé | `define_instance*`, `let_instance*` |
| `LevelComparison` compare les déclarations par leur nom | 7 | aucun trouvé | `levelcomparison*` |
| `WF` et `SF` transmis à Isabelle sans leurs arguments | 5 | aucun trouvé | `coalesce_fair*` |
| Théorème cité dans sa propre preuve, enregistré comme toujours vrai | 5 | aucun trouvé | `theorem_cited*` |
| `ENABLED` ou `\cdot` sous deux `INSTANCE` : lié à une définition factice égale à `FALSE` | 4 | #250 en est proche (complétude) | `instance_wrapper*` |
| Expansion d'`ENABLED` : variables confondues par leur nom, indice décalé sous un quantificateur, argument non visité | 4 | aucun trouvé | `enabled_*` |
| Hypothèse d'un module constant instancié, enregistrée comme toujours vraie | 3 | aucun trouvé | `instance_assumption*` |
| Comparaison de deux `CASE` limitée au premier bras | 3 | #388 (ouvert) pour `LevelComparison` | `levelcomparison_case*`, `case_equality*` |
| Opérateur tenu pour substitutif à travers `\EE` / `\AA` | 3 | aucun trouvé (#355 voisin) | `substitutivity*` |
| Prime distribué sur les arguments d'un opérateur qui n'est pas leibnizien, ou déclaré `STATE` | 2 | #355 en est proche | `primed?_*` |
| Un théorème nommé décale les définitions d'une instance paramétrée | 2 | #385 (ouvert) | `instance_named*` |
| Deux déclarations de même nom confondues | 2 | #387 (ouvert) pour SMT | `repeated_declaration*`, `issue387*` |
| `ENABLEDrewrites` perd `ENABLED` devant un `CASE` | 1 | #389 (ouvert) | `enabledrewrites_case*` |
| Fonction d'un `LET` dans un module instancié : variables décalées | 1 | aucun trouvé | `instance_let_function*` |
| Coalescing : l'ordre des arguments d'un atome dépend de l'ordre des déclarations | 1 | #376 (ouvert) | `coalesce_arg*` |
| `NEW c \in S` avec `S` temporel | 1 | aucun trouvé | `new_bound*` |
| Étiquette qui omet une constante liée sous `\EE` | 1 | aucun trouvé | `label_temporal*` |
| Identifiant accepté après la fin d'une expression (parseur) ; non corrigé ici | 1 | connu de l'amont | `trailing*` |
| Total | 138 | | |

Arrêts brutaux de l'amont sur des entrées légales, non corrigés : théorème cité d'une instance paramétrée dont le module a un `ASSUME` ; instance paramétrée d'un module qui passe une définition en argument ; motif de tuple dans `PICK`, `TAKE` ou un quantificateur d'un module instancié ; `ENABLED (F(x') = x)` avec `CONSTANT F(_)` à l'instanciation. `ENABLEDrewrites` ne termine pas sur `ENABLED (x' = 1 /\ x' = 2)`.
