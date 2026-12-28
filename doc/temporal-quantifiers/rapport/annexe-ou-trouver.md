# Annexe E. Emplacement des éléments cités

Cette annexe donne l'emplacement de chaque élément cité dans le rapport. Les chemins des sections E.1 à E.5 et E.7 sont relatifs à la racine du dépôt de tlapm. Ils valent pour le commit `7c583da4` (la version décrite), sauf ceux de ce rapport, ajouté ensuite dans `doc/temporal-quantifiers/rapport/`. Ce commit se trouve sur la branche `claude/temporal-exists-exploration` d'un *fork*, c'est-à-dire d'une copie du dépôt de tlapm, et non dans le dépôt officiel ; la section D.1 dit comment l'obtenir. L'amont est le commit `342a7440`.

## E.1 Pour utiliser `\EE` dans une preuve

| Élément cherché | Fichier |
|---|---|
| la documentation des règles `EEIntro`, `EEElim`, `AAIntro`, `AAElim`, `EETrace`, `EEInsert` | `library/TLAPS.tla` |
| les deux énoncés fondamentaux, `TraceExists` et `InsertExists` | `library/AuxKernel.tla` |
| la variable d'historique | `library/AuxHistory.tla` |
| la prophétie, simple ou avec un indice | `library/AuxProphecy.tla`, `library/AuxProphecyArray.tla` |
| le bégaiement, par compteur ou par ensemble | `library/AuxStuttering.tla`, `library/AuxStutterSet.tla` |
| l'horloge et l'insertion générale | `library/AuxClock.tla`, `library/AuxInsert.tla` |
| la preuve d'un module `X` de la bibliothèque | `library/X_proofs.tla` |
| les exemples, classés du plus simple au plus complet | `examples/temporal_quantifiers/`, avec un `README.md` |
| le quiz | `examples/temporal_quantifiers/6_combined/Quiz*.tla` |
| l'exemple publié du verrou (section 7.6) | `examples/temporal_quantifiers/8_published_locks/`, avec un `README.md` et l'origine des modules publiés dans `examples/temporal_quantifiers/8_published_locks/ORIGIN.md` |
| les étapes que tlapm doit refuser dans les exemples | `examples/temporal_quantifiers/negative_controls/` |

## E.2 Le code de tlapm

| Rôle | Fichier | Chapitre |
|---|---|---|
| lecture du texte par l'analyseur par défaut | `src/alexer.mll`, `src/expr/e_parser.ml`, `src/proof/p_parser.ml`, `src/module/m_parser.ml`, avec les outils de `src/pars/` | 10 |
| lancement de SANY et lecture de son fichier XML | `src/sany/xml.ml` | 10 |
| conversion du résultat de SANY ; refus propres à SANY | `src/sany/sany.ml` | 10 |
| ordre dans lequel les modules sont traités | `src/module/m_dep.ml` | 10 |
| répertoires où un module est cherché ; lecture des modules et avertissement si un fichier remplace un module de la bibliothèque | `src/params.ml` (fonction `search_path`), `src/module/m_save.ml` | 10 |
| élaboration d'un module : `EXTENDS`, `INSTANCE`, sous-modules (remplace aussi `m_flatten.ml`, qui existe en amont) | `src/module/m_elab.ml` | 10, 12 |
| identité des unités d'un module, noms visibles à un endroit | `src/module/m_scope.ml`, avec les règles en tête de `src/module/m_scope.mli` | 10 |
| remplacement des noms d'une expression par des numéros | `src/expr/e_anon.ml` | 10 |
| parties nommées, comme `F!1` | `src/expr/e_deref.ml` | 10 |
| niveaux des expressions | `src/expr/e_levels.ml` | 10, 12 |
| condition sur les opérateurs passés à une instance | `src/expr/e_substitutive.ml` | 12 |
| empreintes et résultats enregistrés | `src/backend/fingerprints.ml` | 10 |
| génération des obligations, marques et temps des faits, citation d'un théorème d'instance | `src/proof/p_gen.ml` | 10 |
| type des marques | `src/expr/e_provenance.ml` | 10, 12 |
| aiguillage d'une obligation vers une règle ou un prouveur | `src/backend/prep.ml` | 10, 11 |
| traduction vers les arbres du vérificateur (écrite à la main, à croire) | `src/expr/temporal_quantifiers/ee_translate.ml` | 11 |
| recherche du certificat (aucune erreur n'y fait accepter un énoncé faux) | `src/expr/temporal_quantifiers/ee_search.ml` | 11 |
| vérificateur (engendré par Isabelle, à ne pas modifier) | `src/expr/temporal_quantifiers/ee_checker.ml` | 11, 15 |
| message de refus | `src/expr/temporal_quantifiers/ee_explain.ml` | 11 |
| affichage des termes | `src/expr/temporal_quantifiers/ee_print.ml` | 11 |
| appel de l'ensemble | `src/expr/e_tquant.ml` | 11 |
| condition d'`ENABLEDrules` | `src/expr/e_enabled_rules.ml` | 12 |
| `ENABLED` et `\cdot` à travers `INSTANCE` | `src/expr/e_wrapper.ml` | 12 |

## E.3 La preuve en Isabelle

Tous les fichiers sont dans `verified/temporal_quantifiers/`. Le fichier `README.md` de ce répertoire en donne le plan.

| Élément cherché | Fichier |
|---|---|
| comportements, bégaiement | `Behaviors.thy` |
| formules, `insensitive`, `independent` | `Formulas.thy` |
| définition de `\EE`, introduction, élimination | `Temporal_Quantifiers.thy` |
| TRACE et INSERT | `Kernel_Axioms.thy` |
| contre-exemples aux règles sans leurs conditions | `Counterexamples.thy` |
| arbre des termes, `si`, `level` | `checker/Syntax.thy` |
| `eval` | `checker/Evaluation.thy` |
| `denotes_EE`, `si_insensitive` | `checker/Syntax_Soundness.thy` |
| `check` | `checker/Checker.thy` |
| `derived_facts_ok`, `valid_obligation`, validité de chaque règle | `checker/Checker_Soundness.thy` |
| `checker_sound` | `checker/Closed_Formulas.thy` |
| modèle des preuves, `module_sound` | `proofs/Modules.thy` et les autres théories de `proofs/`, avec le tableau de correspondance dans `proofs/README.md` |
| lien entre le vérificateur et le modèle, `checker_obligation_accepted` | `proofs/Instance.thy` |
| `ENABLEDrules`, `ENABLEDrules_needs_condition` | `proofs/Enabled_Rules.thy` |
| valeurs dans ZFC, `checker_sound_ZFC` | `zfc/TLA_Values.thy` |

| Action | Commande |
|---|---|
| vérifier les trois premières sessions | `./check.sh` |
| vérifier la quatrième | `./check_zfc.sh` (demande `ZFC_in_HOL`) |
| comparer le code engendré et celui du dépôt | `./export.sh --check` ; sans Isabelle, le script affiche `isabelle not found` et échoue |
| lister les énoncés à relire | `tools/trusted_statements.py --short` |

## E.4 Les tests

| Contenu | Emplacement |
|---|---|
| théorèmes faux que tlapm doit refuser | `test/soundness_tests/*_stest.tla` |
| tests de comportement, un répertoire par sujet | `test/fast/` ; pour `\EE`, `test/fast/temporal_quant/` |
| tests du vérificateur et de la traduction, tests aléatoires | `test/ocaml/` |
| noms entre modules : théorèmes faux, modules légaux, familles de modules tirées au hasard | `test/soundness_tests/names_*_stest.tla`, `test/fast/language/names_*_test.tla`, `test/ocaml/names_test.ml` |
| théorèmes d'instances : hypothèses comparées à un modèle, sur des modules tirés au hasard ; citation d'une instance avec paramètres | `test/ocaml/facts_test.ml`, `test/soundness_tests/instance_parameter_theorem_*_stest.tla`, `test/fast/language/instance_parameter_theorem_cite_test.tla` |
| ordre de recherche des modules, module de la bibliothèque remplacé | `test/fast/language/search_path/` |
| comparaison des énoncés de la bibliothèque avec leurs preuves | `test/TOOLS/check_library_statements.py` |

## E.5 Les options utiles pour observer tlapm

| Option | Effet |
|---|---|
| `--parser sany` | utilise SANY au lieu de l'analyseur par défaut |
| `-I REP` | cherche aussi les modules dans le répertoire `REP`, après le répertoire courant et avant celui du fichier à vérifier (section 10.5) |
| `--toolbox a b` | ne traite que les lignes `a` à `b`, et affiche les obligations non prouvées ; `0 0` désigne tout le fichier |
| `--cleanfp` | oublie les résultats enregistrés (section 10.4) |
| `--verbose` | affiche les étapes du traitement |
| `--summary` | liste les preuves omises ou manquantes |
| `--strict` | signale ces preuves et donne un code de retour non nul |
| `--debug tquant` | affiche les hypothèses d'une obligation de `\EE` avec leur statut ; `--debug tquant,tquant-all` affiche aussi les autres faits |

La variable d'environnement `TLAPM_CACHE_DIR` choisit le répertoire des résultats enregistrés. `TLAPM_CACHE`, qui existe en amont, n'est plus acceptée avec les valeurs `gen` et `use` (section 10.4).

## E.6 Le matériel de ce rapport

Ces chemins sont relatifs au répertoire du rapport.

| Contenu | Emplacement |
|---|---|
| figures | `fig/*.svg` |
| programmes qui dessinent les figures | `fig/figures.py` (1 à 12 et 14 à 17), `fig/figures_verrous.py` (13), `fig/figures_partie3_4.py` (18 à 26), `fig/figures_partie5.py` (27 et 28), avec les couleurs dans `fig/dessin.py` |
| modules des parties I et II | `code/*.tla` ; résultats dans `code/out/` |
| exécution d'un module avec les deux analyseurs | `code/run.sh` |
| comparaison des extraits TLA+ du texte avec les fichiers | `code/verifie_extraits.py` ; usage : `python3 code/verifie_extraits.py partie*.md annexe*.md defauts.md`. Un extrait de la section 18.5 vient d'un module publié, et n'est contrôlé que si l'on donne son dossier |
| contrôle des liens, des renvois, des numéros et des chemins du rapport | `code/verifie_rapport.py` |
| recherche des refinement mappings (tableau 3) | `code/recherche/` |
| preuves à recopier et leurs variantes (section 7.3) | `code/Canevas.tla`, `code/MemoireEquite.tla`, `code/TemoinVariable.tla` |
| fichiers et sorties des chapitres 10 et 11 | `code/partie3/`, décrits dans `LISEZMOI.txt` |
| théorèmes faux du chapitre 12, avec les réponses des deux versions | `code/partie3/trous/` |
| sorties des chapitres 10 et 11 refaites avec la version décrite | `code/partie3/brut/version_7c583da4/` |
| exemples de la section 10.6 : noms, instances, constructions refusées | `code/partie3/trous/noms/`, `code/partie3/trous/noms/refus/` ; résultats dans `code/partie3/trous/noms/resultats.txt` et `code/partie3/trous/noms/refus/resultats.txt` |
| exemples de [defauts.md](defauts.md), dans des modules complets, avec les réponses de trois versions | `code/defauts/`, décrits dans `LISEZMOI.txt` |
| exemples des sections 18.2, 18.3 et 19.1 | `code/partie5/parties_nommees/`, `code/partie5/noms_version2/`, `code/partie5/deux_constantes/` |
| primes et opérateurs passés à une instance, théorèmes faux des lignes L02 et L03 (annexes F.1.6 et F.2) | `code/partie3/trous/instance_primes/`, résultats dans `code/partie3/trous/instance_primes/resultats.txt` |
| réponses de l'amont à 553 fichiers de théorèmes faux, puis, avec SANY, à ceux qu'il prouve ; réponses de la version décrite (section 12.5) | `code/controler/amont_554.txt`, `code/controler/amont_554_sany.txt`, `code/controler/decrite_554.txt` |
| théories des chapitres 13 et 15 | `code/partie4/isabelle/`, avec la sortie d'Isabelle dans `code/partie4/isabelle/build_7c583da4.txt` |
| sorties des contrôles de l'annexe D | `code/controler/` |
| scripts qui les refont | `code/controler/rejouer_d2.sh` (un peu plus de deux minutes), `code/controler/compter_faux.sh` (théorèmes faux prouvés par un tlapm donné) |
| exemples publiés : variantes du verrou avec TLC, extraits de deux modules avec tlapm, théorèmes d'une instance avec paramètres (sections 7.6, 10.6 et 18.5) | `code/exemples_publies/`, décrit dans `LISEZMOI.txt` |
| lemme de raffinement du quiz sans `\EE`, donné à l'amont | `code/controler/refinement_seul/` |
| résultats périmés, coût d'une modification, modules non vérifiés, mémoire (sections 10.4, 10.5, 19.1 et D.3.9) | `code/confiance/cache/`, `code/confiance/cout/`, `code/confiance/modules/`, `code/confiance/memoire/` |
| copies des documents de travail d'où viennent les derniers nombres (section E.7) | `code/sources/` |

## E.7 Les documents de travail

Ces documents sont en anglais, sauf le premier et le dernier. Ils contiennent les détails et l'historique des décisions. Ils n'ont pas été écrits pour un lecteur extérieur.

| Sujet | Document |
|---|---|
| rapport d'exploration ; ses règles sont en partie remplacées | `doc/temporal-quantifiers/RAPPORT.md` |
| notes, essais et audits de l'exploration | `doc/temporal-quantifiers/exploration/` |
| rapport de fusion, sur la première version complète (`2cd28190`) : tests, taille du code qu'il faut croire | `doc/temporal-quantifiers/exploration/industrial/merge-report.md` |
| rapport d'intégration, sur l'état qui a précédé cette version | `doc/temporal-quantifiers/exploration/industrial/integration-report.md` |
| sémantique en Isabelle, choix des définitions | `doc/temporal-quantifiers/exploration/industrial/isabelle/REPORT-semantics.md` |
| vérificateur prouvé | `doc/temporal-quantifiers/exploration/industrial/isabelle/REPORT-checker.md` |
| modèle des preuves et ZFC | `doc/temporal-quantifiers/exploration/industrial/foundations-report.md` |
| principes fondamentaux et théorèmes dérivés | `doc/temporal-quantifiers/exploration/industrial/kernel/REPORT.md` |
| bibliothèque | `doc/temporal-quantifiers/exploration/industrial/library-report.md` |
| rapport sur le code OCaml | `doc/temporal-quantifiers/exploration/industrial/ocaml-report.md`, `doc/temporal-quantifiers/exploration/industrial/ocaml-rest-report.md` |
| mesures de la version décrite, avec leurs commandes | `code/sources/FINAL.md` |
| rapport sur les exemples | `code/sources/examples.md` |
| règles pour les noms entre modules (section 10.6), avec leur justification | `code/sources/names-design.md` |
| première comparaison sur `tlaplus/Examples` (section 18.5) | `code/sources/tla-examples.md` |
| dernière comparaison sur `tlaplus/Examples` (section 18.5) | `code/sources/real.md` |
| liste des défauts trouvés depuis la campagne 4, une ligne par cause | [defauts.md](defauts.md) et `defauts.tsv` |

Les chemins en `code/` sont relatifs au dossier de ce rapport. Les documents de ce dossier `code/sources/` citent parfois des chemins qui commencent par `ind/` : c'était le répertoire de travail, qui n'est pas publié. Les rapports des recherches menées depuis la campagne 4 (chapitre 18) s'y trouvent aussi ; [defauts.md](defauts.md) en donne les résultats.

## E.8 Version sur laquelle chaque mesure a été faite

Les mesures qui ne figurent pas dans ce tableau ont été faites avec la version décrite, ou avec celle que le texte nomme à côté du nombre. Pour les autres, la dernière colonne dit pourquoi elles valent encore, ou ce qui n'a pas été refait. Les différences entre versions ont été lues avec `git diff`.

| Mesure | Section | Commit | Pourquoi elle vaut encore |
|---|---|---|---|
| obligation et certificats des étapes suivies ; théorie `Etape_Suivie` | 11.4, 15.5 | `2cd28190` | la traduction n'a changé que par un message d'erreur ; Isabelle a accepté la théorie avec les définitions de la version décrite |
| deux séries de 60 000 traductions | 11.2, 18.1 | `664fa195`, même code que `2cd28190` | même raison |
| autres volumes tirés au hasard | 18.1 | `2cd28190` ou un état qui l'a précédé de peu | non refaits en entier ; les tests de la section D.3.6 l'ont été |
| mutations | 18.1 | avant `2cd28190` | non refaites ; les fichiers modifiés ont peu changé |
| estimation de ce coût sur 70 modules | D.3.9 | version d'essai, juste avant `727dbb91` | non refaite ; le calcul de l'empreinte n'a pas changé depuis `727dbb91` |
| théorèmes faux et raisons des refus, analyseur par défaut | 12.5, D.4.1 | `159af85c` | seul `src/sany/sany.ml` a changé ensuite, et cet analyseur ne l'utilise pas |
| théorèmes faux donnés à l'amont | 12.5, D.4.1 | `342a7440` | 545 fichiers, puis les huit ajoutés par les dernières corrections ; les premiers n'ont pas changé |
| 37 fichiers avec preuves du dossier `examples/` de l'amont | 12.5 | `342a7440` et `2cd28190` | non refait |
| sessions Isabelle, comparaison du programme engendré, ZFC, TLC | D.3.1, D.3.2, D.3.5, D.4.3 | `0de92468` | aucune théorie ni aucun exemple n'a changé depuis |
| durées des sessions (tableau 19) | 16.3 | `2cd28190` | ordre de grandeur |
| `make` et extraction d'Isabelle, dans un clone neuf | D.1 | `2cd28190` | non refait |
| preuves de `tlaplus/Examples` | 18.5 | `2cd28190`, puis `0de92468` | la version décrite produit les mêmes obligations ; quatre modules ont été rejoués avec les prouveurs |
| obligations des 430 fichiers de `tlaplus/Examples` | 18.5 | `159af85c`, comparé à `0de92468` | ensuite, seule la lecture avec SANY a été réparée |
