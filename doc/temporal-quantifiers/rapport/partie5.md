# Partie V. Juger le résultat

Cette partie donne au lecteur de quoi juger lui-même le travail : ce qu'il faut croire, où sont les faiblesses, et ce qui mérite d'être gardé.

- Le chapitre 17 dresse la liste de ce qu'il faut croire pour accepter un théorème avec `\EE`.
- Le chapitre 18 présente les recherches de théorèmes faux et leur évolution, puis un essai sur 75 modules publiés.
- Le chapitre 19 réunit les limites connues.
- Le chapitre 20 contient notre jugement sur chaque partie et un ordre d'intégration.

Les nombres valent pour la version décrite, le commit `7c583da4`, sauf mention contraire. Une mesure faite sur un autre état est accompagnée du numéro de cet état. Trois états antérieurs reviennent souvent, car des recherches ont porté sur eux :

- `2cd28190`, la première version complète ;
- `33283c5c`, *poussé* le 26 décembre 2026, c'est-à-dire envoyé au dépôt distant par `git push` ;
- `0de92468`, l'état examiné par la dernière recherche de défauts.

La version décrite a été poussée le 28 décembre, sur une branche d'un fork de tlapm (section D.1). *Attaquer* une version, c'est chercher à lui faire prouver un théorème faux. Les dernières corrections n'ont pas été attaquées (section 18.3). Un *agent* est ici un programme fondé sur un modèle de langage.

## 17. La base de confiance : peu de code propre à `\EE`, et tout le reste de tlapm

Ce chapitre décrit la *base de confiance*, c'est-à-dire l'ensemble des éléments dont une erreur pourrait faire accepter un théorème faux. Il sépare ce que toute preuve TLAPS demande déjà de croire et ce que `\EE` y ajoute. Il précise ensuite ce que la preuve Isabelle ne couvre pas.

### 17.1 La partie propre à `\EE` est petite devant le reste

TLAPS n'a pas de noyau au sens d'Isabelle (section 13.1). Aucun petit programme n'y contrôle l'ensemble d'une preuve. Une erreur dans l'analyse du texte, dans `INSTANCE` ou dans une traduction peut donc produire un théorème faux, quel que soit le soin apporté aux règles de `\EE`.

La figure 27 compare les tailles des programmes concernés.

![Figure 27. La taille du code qu'il faut croire](fig/fig27-taille-a-croire.svg)

*Figure 27. Lignes de fichiers `.ml`, commentaires compris. La première barre compte aussi les tests, et 163 lignes d'`e_provenance.ml` et d'`e_wrapper.ml` qui figurent également dans la dernière. Orange : à croire ; vert : prouvé.*

La première barre est commune à toutes les preuves. Les deux autres montrent la partie propre à `\EE`, dans deux versions successives de ce travail. Les premières règles étaient écrites à la main en OCaml et justifiées par des arguments sur papier. Dans la version décrite, la décision revient au vérificateur prouvé du chapitre 15.

Le code à croire est passé de 2 623 à 801 lignes, soit environ 70 % de moins. Il ne contient plus aucune règle de déduction. La comparaison vient du rapport sur la première version complète (annexe E.7), complétée par `wc -l` sur la version décrite ; elle compte les commentaires et exclut les tests. Sans commentaires ni lignes vides, il reste 635 lignes à croire. Ce total ne compte pas les quelques lignes de `prep.ml` qui appellent les règles.

La figure montre aussi la limite de ce progrès. Même réduite à zéro, la partie orange de `\EE` laisserait intactes les 52 000 lignes du reste.

### 17.2 La traduction est l'élément propre à `\EE` à relire en premier

Le tableau 20 donne les éléments propres à `\EE`. C'est la liste de référence de ce rapport ; les autres chapitres n'en donnent que des résumés. La dernière colonne dit ce que produirait une erreur, ce qui permet de juger où porter la relecture.

| Élément | Taille | Contrôle effectué | Effet d'une erreur |
|---|---|---|---|
| Définition de `\EE` et énoncés Isabelle | 58 énoncés et définitions, 283 lignes (section D.3.3) | relus par des modèles de langage ; à lire par le lecteur | les théorèmes parleraient d'une autre notion que `\EE` |
| Propriétés des valeurs de TLA+ | hypothèses de `checker_sound` (section 16.2) | prouvées pour les ensembles de ZFC, avec les axiomes de `ZFC_in_HOL` | TRACE ou INSERT pourrait être faux |
| Vérificateur, `ee_checker.ml` | 1 137 lignes engendrées | prouvé dans Isabelle ; fichier comparé à ce qu'Isabelle engendre | une étape fausse serait acceptée |
| Traduction, `ee_translate.ml` | 581 lignes | testée, relue ; non prouvée | le vérificateur répondrait juste sur une autre formule, ou sans connaître une hypothèse |
| Appel du vérificateur, début de `e_tquant.ml` | 57 lignes | testé, relu | un refus serait lu comme une acceptation |
| Appel des règles, dans `prep.ml` | quelques lignes | testé, relu | une étape serait acceptée sans contrôle |
| Type des marques, `e_provenance.ml` | 58 lignes hors tests | testé, relu | une hypothèse passerait pour un fait prouvé |
| Forme interne d'`ENABLED` dans une instance, `e_wrapper.ml` | 105 lignes hors tests | testée, relue | `ENABLED` recevrait un autre sens |
| Pose des marques par tlapm | répartie dans `src/proof` et `src/module` | prouvée dans un modèle ; accord avec le code établi par lecture, sauf pour un cas récent (section 17.4) | une hypothèse passerait pour un fait prouvé |
| Énoncés de la bibliothèque `Aux*` | 556 lignes, commentaires compris | prouvés par TLAPS (396 obligations) ; égalité avec les énoncés prouvés contrôlée par un script | un théorème de bibliothèque serait faux |
| Noyau d'Isabelle, générateur de code, compilateur OCaml | extérieurs au projet | non contrôlés par nous | la preuve du vérificateur perdrait sa garantie |

*Tableau 20. La base de confiance propre à `\EE`. Les tailles sont celles de `wc -l`, sauf mention contraire.*

Les 801 lignes à croire sont la somme de quatre lignes du tableau : la traduction (581), l'appel (57), le type des marques (58) et la forme interne d'`ENABLED` (105).

Deux éléments n'y figurent pas, parce qu'aucune erreur n'y fait accepter un énoncé faux. La recherche du certificat (253 lignes) ne peut que manquer une preuve. L'explication des refus et l'affichage (879 lignes) ne peuvent que donner un mauvais message.

La traduction est l'élément le plus important de ce tableau. Elle est la plus grande partie écrite à la main, et aucun théorème ne la couvre. Le lecteur qui ne relit qu'un seul fichier OCaml doit relire celui-là.

### 17.3 Toute preuve TLAPS demande de croire environ 52 000 lignes d'OCaml et les prouveurs

Le tableau 21 donne la partie commune. Elle intervient aussi dans une preuve avec `\EE`, puisque la plupart des étapes n'utilisent aucune règle de `\EE`.

| Élément | Taille | Contrôle dans ce travail | Effet d'une erreur |
|---|---|---|---|
| Analyse du texte | 6 189 lignes et une partie de `expr` ; SANY en plus | testée ; comparaison des deux analyseurs | tlapm prouve un autre énoncé que celui qui est écrit |
| `EXTENDS`, `INSTANCE` | 3 781 lignes | testés, avec des modules tirés au hasard ; modèle prouvé pour les seules marques | un théorème est importé sans son hypothèse, ou avec un autre sens |
| Arbres, substitution, niveaux, expansion | environ 13 100 lignes | testés, avec comparaisons aléatoires pour la substitution et l'égalité | une variable en remplace une autre |
| Génération des obligations | 2 781 lignes | testée ; modèle prouvé pour les marques et les temps | une obligation manque, ou une hypothèse est de trop |
| Traductions vers les prouveurs | environ 13 200 lignes | testées, avec des formules tirées au hasard | le prouveur répond à une autre question |
| Lancement des prouveurs, empreintes | 7 455 lignes | testés | un ancien résultat sert à tort |
| Outils communs, options, programme principal | 5 877 lignes | testés | une option ou un fichier est mal pris en compte |
| LS4, Z3, Zenon | Zenon compte 13 971 lignes dans le dépôt ; les deux autres sont extérieurs | LS4 et la traduction vers lui testés sur 2 300 formules aléatoires | une obligation fausse est déclarée prouvée |
| Isabelle/TLA+ | logique d'objet et noyau d'Isabelle | non étudié | même effet, pour les obligations qui lui sont envoyées |

*Tableau 21. La base de confiance commune à toutes les preuves. Les tailles viennent de `wc -l` sur les répertoires du tableau 13, après regroupement ; celle des arbres exclut les fichiers propres à `\EE`, et celle de Zenon vient de `wc -l zenon/*.ml`.*

La taille de cette partie a peu changé : 52 415 lignes de fichiers `.ml`, contre 51 604 en amont. Son contenu a beaucoup changé. Hors des fichiers propres à `\EE`, les changements ajoutent 8 778 lignes dans `src/` et en retirent 8 047, d'après `git diff --numstat`. Ce compte inclut les interfaces et les commentaires. Le tableau 22 donne les quatre fichiers qui perdent le plus de lignes.

| Fichier | Rôle | Ajoutées | Retirées |
|---|---|---|---|
| `src/expr/e_action.ml` | `ENABLED` et `\cdot` | 222 | 2 333 |
| `src/expr.mli` | interface commune des expressions | 31 | 1 021 |
| `src/module/m_elab.ml` | élaboration des modules (section 10.6) | 1 187 | 868 |
| `src/expr/e_level_comparison.ml` | `LevelComparison`, pragma de TLAPS pour les étapes où seul change le niveau des opérateurs déclarés | 109 | 824 |

*Tableau 22. Les quatre fichiers qui perdent le plus de lignes, entre l'amont et la version décrite (`git diff --numstat`).*

Une partie de ces changements est une réorganisation, et non une correction. Le premier fichier a été découpé en sept modules, qui comptaient ensemble 1 489 lignes au lieu de 3 176, d'après le rapport sur le code (annexe E.7). Le troisième a été presque entièrement récrit pour corriger le sens des noms entre modules ; la section 18.3 décrit les erreurs commises à cette occasion. Pour les principales étapes de cette réorganisation, ce que reçoivent les prouveurs, sauf Isabelle, a été comparé avant et après sur 907 modules. Sept modules diffèrent, et ce rapport explique ces différences. Le code nouveau n'a pourtant pas l'ancienneté de celui qu'il remplace.

### 17.4 La preuve Isabelle ne couvre ni la traduction, ni `INSTANCE`, ni les prouveurs

La partie IV établit des théorèmes sur un vérificateur et sur un modèle. Les points suivants restent en dehors.

1. **La fidélité de la traduction.** Le théorème suppose que l'arbre transmis a le sens de la formule TLA+. Des tests et des relectures appuient cette hypothèse, sans la prouver.
2. **L'accord entre le modèle des preuves et le code OCaml.** Il a été établi en lisant les deux, construction par construction, avec un tableau de correspondance (`proofs/README.md`). Un participant d'une recherche de défauts (campagne 4, chapitre 18) a revu une partie de ce tableau : les marques et le calcul des temps. Un cas ajouté par les dernières corrections (section 18.3) n'y figure pas. Quand une preuve cite un théorème d'une instance paramétrée, comme `I(h)!L`, tlapm ajoute lui-même un fait marqué « prouvé » à l'obligation qui justifie cette citation. Le modèle ne décrit pas ce cas.
3. **`EXTENDS`, `INSTANCE`, les niveaux, l'expansion des définitions et le remplacement des formules par des atomes.** Le modèle les suppose corrects.
4. **Les autres prouveurs.** Le modèle suppose qu'une obligation acceptée par LS4 ou par un solveur est vraie.
5. **Les formules mal formées dans le modèle.** Une ligne du tableau de correspondance n'est justifiée que pour les formules *bien formées*, où le corps de chaque `\EE` est insensible au bégaiement. La section 16.1 en donne un contre-exemple. Un relecteur a cherché à exploiter cet écart sans y parvenir.
6. **Les sources Isabelle elles-mêmes.** Isabelle accepte qu'un fichier déclare un axiome. Le script `check.sh` cherche donc le mot dans les théories, et s'arrête s'il en trouve un. C'est une recherche dans le texte, et non un contrôle fait par le noyau.
7. **Le lien entre les théories et le fichier OCaml.** Le fichier `ee_checker.ml` contient une empreinte des théories dont il vient et une empreinte de son propre code. Un test de l'intégration continue les recalcule, sans Isabelle : il échoue si l'un des deux a changé sans l'autre. L'intégration continue ne refait pas les preuves.

Les points 6 et 7 ne sont pas des erreurs de la version décrite. Ils disent ce qu'une modification future devrait contrôler à la main.

**Conséquence pratique.** Pour un théorème avec `\EE`, l'effort de relecture le plus utile porte sur la traduction, puis sur l'accord entre le modèle et le code. Pour la confiance dans l'ensemble d'une preuve, il porte sur `INSTANCE`, `EXTENDS` et les traductions vers les prouveurs, comme le montre le chapitre suivant.

## 18. Les recherches ne trouvent plus de théorème faux dû aux règles, mais en trouvent toujours dans le code commun

Ce chapitre décrit comment nous avons cherché à prouver des théorèmes faux, et ce que ces recherches ont donné. Une *campagne* désigne ici une recherche de théorèmes faux menée sur une version figée, par plusieurs agents, appelés *participants*. Cinq ont eu lieu. Des recherches plus étroites les ont complétées, sur une seule partie de tlapm ou sur une seule correction. La campagne 4 porte sur `2cd28190` ; la campagne 5 et les recherches suivantes portent sur ses corrections successives, jusqu'à `0de92468`. La section 18.5 présente ensuite le contrôle inverse, sur des preuves publiées.

### 18.1 Cinq méthodes complémentaires, dont aucune ne détecte toutes les erreurs

Le tableau 23 présente les méthodes. Sa première ligne vaut pour la version décrite. Les volumes des lignes 2 à 4 viennent de `2cd28190`, ou d'états qui l'ont précédé de peu.

| Méthode | Volume | Résultat | Erreurs non détectées |
|---|---|---|---|
| Théorèmes faux écrits à la main | 554 fichiers, plus 59 théorèmes dans les exemples | 554 refusés avec chaque analyseur ; 59 refusés | les formes auxquelles personne n'a pensé |
| Formules et étapes aléatoires, comparées à un second calcul | 60 000 traductions, dont 5 046 refusées et donc non comparées ; 60 000 formules temporelles ; 40 000 étapes pour chacune de deux règles | aucune erreur | une erreur de lecture de TLA+ commune à la traduction et au calcul de contrôle, écrits par le même auteur ; pour `\EE`, les comportements de plus de deux états |
| Preuves aléatoires entières, données à tlapm et jugées par un calcul écrit séparément | 595 fichiers, 42 839 théorèmes ; 9 383 étapes acceptées, puis jugées | aucun théorème faux accepté ; un arrêt de tlapm, corrigé depuis | 149 étapes que le calcul n'a pas su juger ; les longs comportements ; les règles `EETrace` et `EEInsert` |
| Mutations : une erreur est introduite exprès dans le code | 40 dans la traduction, 7 dans le vérificateur | les tests les détectent toutes | les erreurs d'un autre genre que celles choisies par l'auteur |
| Recherche libre d'un théorème faux | de deux à six participants par campagne, chacun sur un thème ; puis un participant par recherche étroite | voir 18.2 | ce que le participant n'a pas eu le temps d'essayer |

*Tableau 23. Les méthodes et leurs limites. Les nombres viennent des rapports de fusion, d'intégration et de la campagne 4, et ceux de la première ligne de la dernière exécution de la suite de tests. Avec l'analyseur par défaut, un des 554 fichiers n'a été exécuté que sur `159af85c`, où cet analyseur est le même.*

**Force d'un refus.** « Refusé » ne veut pas dire « reconnu comme faux », mais « non prouvé ». Pour 101 des 425 fichiers que contenait `2cd28190`, un prouveur au moins est arrivé au bout de son délai. Une seconde exécution, avec des délais six fois plus longs, n'a pas trouvé de preuve non plus.

**Une réussite de la suite.** Elle dit que les défauts connus ne sont pas revenus. Elle ne dit rien d'un défaut que la dernière correction vient de créer : la section 18.3 en donne trois exemples.

**Sensibilité des tests.** Les 47 mutations montrent que les tests détectent des erreurs plausibles. Les tests aléatoires en trouvent 43 et les tables d'exemples 40 : aucune des deux familles ne suffit seule. Ces mutations datent d'avant `2cd28190`. Les fichiers qu'elles modifiaient ont peu changé depuis : un message dans la traduction, et une fonction de plus dans le vérificateur, prouvée elle aussi. Les preuves aléatoires entières ont été contrôlées de la même façon : elles détectent neuf erreurs sur dix introduites exprès. Ce résultat vient de séries construites pour viser les conditions des règles. Un premier générateur, qui a produit environ 18 000 des théorèmes, n'en détectait presque aucune. Pour la dixième erreur, un contrôle retiré dans un `\EE` imbriqué, l'auteur de l'essai pense sans l'avoir prouvé qu'elle ne rend aucun énoncé faux acceptable.

**Le sens des noms, avec des modules tirés au hasard.** Un test construit des familles de petits modules, reliés par `EXTENDS` et `INSTANCE`. Il compare le sens que tlapm donne à chaque nom avec un second calcul, écrit séparément à partir des règles de SANY. Sur 900 familles, il n'a trouvé aucune erreur. La version essayée contenait pourtant un défaut de ce genre, qui prouvait `THEOREM FALSE` (section 18.3). Le test ne déclare que des constantes, et il n'a pas rencontré cette forme.

Un second test, `facts_test`, a été écrit avec les dernières corrections. Il contrôle ce que le premier ne regardait pas : les hypothèses que reçoivent les théorèmes d'une instance. Il a trouvé cinq des six erreurs introduites exprès. Sur la version décrite, 300 preuves tirées au hasard, avec 4 170 citations, n'ont montré aucune erreur. Il ne déclare lui aussi que des constantes.

**Contrôle des exemples par TLC.** Ce contrôle ne porte pas sur tlapm, mais sur les raffinements eux-mêmes. TLC a vérifié six d'entre eux, avec les variables auxiliaires écrites comme des variables ordinaires. Les instances sont petites ; la plus grande a 93 064 états distincts. C'est un appui indépendant du code et des preuves (section D.3.5).

### 18.2 Les défauts se trouvent presque tous dans le code commun

Dans chaque recherche, chaque participant devait prouver un théorème faux, avec le droit de lire tout le code. Les défauts trouvés ont ensuite été corrigés, ou les formes concernées refusées avec un message d'erreur. La version décrite n'accepte aucun des énoncés faux trouvés. Pour les 73 causes que [defauts.md](defauts.md) décrit une par une, nous avons exécuté les exemples de nouveau : 62 causes sont corrigées, et 11 donnent un message d'erreur.

À l'exception d'une partie de la relecture du code, les participants n'examinaient pas leur propre travail. Aucun humain n'a participé à ces campagnes.

La figure 28 donne le nombre de causes distinctes à chaque fois. Une *cause* est un endroit du code et une correction ; plusieurs énoncés faux peuvent en venir. La figure compte aussi les défauts trouvés par une relecture ou en écrivant les exemples.

![Figure 28. Défauts trouvés à chaque recherche, selon leur origine](fig/fig28-campagnes.svg)

*Figure 28. Causes distinctes de théorèmes faux, de la recherche la plus ancienne, en haut, à la plus récente. Bleu : code commun à toutes les preuves, cause présente en amont. Orange : code commun, cause créée ou rendue atteignable par ce travail. Gris : code commun, sans origine relevée pour chaque ligne ; quatre causes de l'annexe F.2 en font partie. Violet : règles de `\EE`.*

La figure se lit du haut vers le bas. Le violet disparaît après le troisième rang : aucune recherche suivante n'a trouvé de théorème faux dû aux règles de `\EE`. L'orange apparaît dans onze des treize dernières lignes : nos corrections ont créé des défauts jusqu'à la fin. La dernière ligne n'est pas une recherche. Elle donne ce que les auteurs des dernières corrections et leur relecteur ont trouvé pendant leur travail. La longueur des barres ne montre pas de tendance, car les dernières recherches portaient sur des sujets plus étroits.

Le tableau 24 donne le contenu de chaque ligne. Les corrections ont été faites séparément, puis réunies en une seule version ; plusieurs lignes désignent des recherches sur cette réunion. Le code qui traite les noms entre modules a été récrit. Cette refonte a eu trois versions, examinées l'une après l'autre.

| Recherche | Moyens | Où sont les défauts |
|---|---|---|
| Relecture des premières corrections | 2 relectures | hypothèses imbriquées, `WF` et `SF` transmis à Isabelle, comparaison des niveaux |
| Campagne 1 | 4 participants, environ 1 640 essais | temps des théorèmes cités ; une fonction de niveau trop permissive dans les règles |
| Exemples avec `\EE` | preuves réelles de raffinement | dans les règles : une forme interne d'`ENABLED` dépliée en `FALSE` |
| Campagne 2 | 4 participants, 309 essais ciblés, 4 006 preuves modifiées, 6 000 obligations aléatoires | `ENABLED` et temps à travers `INSTANCE` |
| Campagne 3 | 2 participants, environ 260 essais | `LAMBDA`, fonctions de `LET`, `WF` et `SF` à travers `INSTANCE` |
| Relecture après la campagne 3 | 1 relecteur, environ 66 essais | opérateurs passés en argument, `ENABLEDrewrites` |
| Relecture de tout le code | lecture suivie du nouveau développement | condition d'`ENABLEDrules`, `ENABLEDrewrites` |
| Campagne 4, sur `2cd28190` | 6 thèmes, dont les preuves aléatoires | avec les deux analyseurs : faits cités dans un `BY`, définitions `LOCAL`, sous-modules, variables répétées, `ASSUME` nommés ; avec un seul : parties nommées, nombres et chaînes, `LET` avec `INSTANCE`, module standard remplacé, sous-module qui répète une variable |
| Campagne 5, sur les corrections de la campagne 4 | 6 thèmes | parties nommées ; traductions vers les solveurs SMT et vers Isabelle ; noms entre modules ; nom d'un théorème d'instance |
| Exemples publiés | 75 modules (section 18.5) et le travail qui a suivi | `ENABLED` et `\cdot` à travers `INSTANCE` |
| Empreintes | paires de fichiers presque identiques, essayées avec le même fichier d'empreintes | résultat d'une étape réutilisé pour une autre |
| Trois audits, sur le contenu de `33283c5c` | noms et modules, traductions, règles de `\EE` | noms entre modules ; parties nommées ; anciennes empreintes encore acceptées ; rien dans les règles |
| Parties nommées | 1 participant, 850 familles de modules aléatoires | parties nommées sous une instance |
| Traitement des noms, 1re version | 1 participant, essais à la main et modules aléatoires | déclarations ou sous-modules de même nom ; ordre des modules étendus, avec SANY |
| Réunion des corrections, audit | 1 participant | parties nommées ; noms dans `LET J == INSTANCE A` |
| Traitement des noms, 2e version | 1 participant, même méthode | variables partagées, hypothèses, `ENABLED` |
| Traitement des noms, 3e version | 1 participant ; 317 énoncés faux tirés au hasard | aucun théorème faux ; un arrêt et des preuves perdues |
| Réunion des corrections, relecture | lecture des corrections réunies, avec des essais | nom de module ambigu, constantes de même nom |
| Corrections réunies, jusqu'à `0de92468` | 4 participants : règles de `\EE`, noms entre modules, lecture par SANY, modules publiés | définition de même texte dans deux modules étendus ; dans les parties nommées, `LET` oublié et étiquette mal cherchée (une étiquette, écrite `lab ::`, nomme une partie d'une expression) ; `CASE "$Other"` avec SANY ; ordre de recherche des fichiers ; rien dans les règles |
| Dernières corrections | leurs tests, une relecture et un contrôle avant l'envoi | ordre des modules d'un `EXTENDS` dans une archive jar, avec SANY |

*Tableau 24. Moyens et résultats. Les sept premières lignes viennent du rapport d'exploration et des rapports sur le code ; les autres, des rapports de recherche, réunis dans [defauts.md](defauts.md). Les causes qui demandent l'option de mise au point `--debug rw` ne sont pas comptées.*

**Deux familles réunissent 48 des 73 causes** que `defauts.md` décrit une par une, c'est-à-dire celles de la campagne 4 et des recherches suivantes, et une plus ancienne. La première est celle des *noms entre modules* : après `EXTENDS` ou `INSTANCE`, un nom désigne une autre définition que celle que TLA+ prévoit. Les sections 10.6 et 12.6 en donnent des exemples. La seconde est celle des *parties nommées*. En TLA+, `G!1` désigne la première partie de la définition `G`, et tlapm choisissait parfois la mauvaise. En voici un exemple, avec SANY.

```tla
---- MODULE A ----
CONSTANT c
P == c
G == <<P, 1>>
====
---- MODULE Main ----
EXTENDS A, Integers, TLAPS
I == INSTANCE A WITH c <- c + 1
THEOREM I!G!1 = c   BY DEF P
====
```

Dans l'instance `I`, la constante `c` devient `c + 1`. La première partie de `I!G` est donc `c + 1`, et le théorème est faux. L'amont le prouve : il lit `P` à la place de `I!P`, et perd le remplacement. La version décrite refuse l'étape.

Trois précautions s'imposent avant toute comparaison entre lignes.

- Les moyens diffèrent d'une ligne à l'autre. Une barre plus longue peut venir d'un effort plus grand.
- Le regroupement en « causes » dépend du jugement de celui qui compte.
- Un défaut peut dépendre de l'analyseur. Des 73 causes, 33 se montrent avec les deux analyseurs, 19 avec l'analyseur par défaut seul et 21 avec SANY seul. SANY n'est donc pas une protection suffisante, alors qu'il doit remplacer l'analyseur par défaut.

### 18.3 Trois causes sur quatre existaient avant ce travail, mais nos corrections en ont créé d'autres

Cette section donne le compte des causes, la place des règles, les défauts créés par nos corrections, puis l'état des dernières corrections.

**Le compte.** Le total de la figure 28 est de 103 causes : 101 dans le code commun, et 2 dans la première version des règles. Environ trois sur quatre existaient en amont, où la plupart se reproduisent sans `\EE`. Les 25 autres viennent de ce travail (annexe F.2). L'annexe F donne les défauts et leurs tests ; ses lignes ne suivent pas exactement ce compte (section F.1).

Les 73 causes décrites une par une dans [defauts.md](defauts.md) donnent la même proportion : 54 en amont et 19 dues à ce travail. Le partage dépend de l'état considéré. Sur les 59 qui se reproduisent avec `2cd28190`, 53 viennent de l'amont, soit neuf sur dix. Treize des quatorze autres ont été créées ensuite, par nos corrections.

**Aucune cause dans les règles actuelles.** Aucune recherche n'a trouvé de théorème faux dû au vérificateur prouvé, à sa traduction ou aux énoncés Isabelle. Les campagnes 4 et 5, l'un des trois audits et la dernière recherche portaient en partie sur eux. Dans la campagne 4, environ 70 traductions ont été relues à la main, et 430 cas supplémentaires comparés par programme. Dans la dernière recherche, un programme de contrôle a jugé fausses 9 024 étapes tirées au hasard. tlapm en a refusé 9 019 ; pour les cinq autres, c'est le programme de contrôle qui se trompait. Le vérificateur avait en revanche un défaut d'un autre genre : `EEIntro` refusait des étapes justes, quand le témoin contient une conjonction dans une autre. Il a été corrigé et prouvé de nouveau.

Un défaut du code commun peut en revanche fournir un fait faux à une règle correcte. La preuve qui en résulte contient bien une étape sur `\EE` (section 12.6). Quatre des 73 causes ont un exemple de ce genre.

**Nos corrections ont créé des défauts.** Les corrections du sens des noms entre modules en donnent l'exemple le plus net. L'amont copiait le texte d'un module étendu et cherchait de nouveau le sens de chaque nom. Il fallait changer cette méthode. Six versions successives de ce code ont prouvé un énoncé faux. Le tableau 25 les numérote.

| Version | Poussée | Énoncé faux prouvé | Recherche qui l'a trouvé (figure 28) |
|---|---|---|---|
| 1 : première correction, après la campagne 4 | non | `FALSE`, avec l'analyseur par défaut | Campagne 5 |
| 2 : correction de la version 1 | oui, dans `33283c5c` | `FALSE`, avec les deux analyseurs | Trois audits |
| 3 : 1re version de la refonte | non | `FALSE`, avec les deux analyseurs | Traitement des noms, 1re version |
| 4 : 2e version de la refonte | non | `FALSE`, avec les deux analyseurs | Traitement des noms, 2e version |
| 5 : 3e version de la refonte | non | `FALSE`, avec les deux analyseurs | Corrections réunies |
| 6 : `0de92468` | non | un autre énoncé, avec SANY et un module placé dans une archive jar | Dernières corrections |

*Tableau 25. Les versions du code des noms qui ont prouvé un énoncé faux. La version décrite est la septième. Source : [defauts.md](defauts.md).*

Voici un exemple avec la version 2.

```tla
EXTENDS M1, TLAPS              \* M1 contient  LOCAL D == 1
---- MODULE U ----
INSTANCE Z                     \* Z contient  D == 2
THEOREM T2 == D = 2   BY DEF D
====
LOCAL D == 1
---- MODULE T ----
EXTENDS U
THEOREM F == FALSE   BY T2, 1 # 2 DEF D, T2
====
```

Dans `U`, `D` vaut 2, et `T2` est vrai. En copiant `U` dans `T`, tlapm donnait à `D` le sens de la définition écrite après `U`, qui vaut 1. Le fait `T2` devenait `1 = 2`, et `FALSE` était prouvé, avec les deux analyseurs. L'amont refuse cette étape.

**Une version qui prouvait `FALSE` par nos corrections a été poussée.** Le 26 décembre à 23 h 39 (temps universel), nous avons poussé l'état `33283c5c`, alors que trois audits de son contenu étaient en cours. Tous les tests passaient. Dix-neuf minutes plus tard, le premier rapport d'audit donnait l'exemple ci-dessus. Le rapport de la campagne 5 avait pourtant noté que cette correction n'avait été essayée que par son auteur, et qu'il fallait l'examiner en premier.

Cet état contient 28 des 73 causes. Vingt et une viennent de l'amont, et sept de ce travail. L'une des sept touche aussi les anciens résultats : le fichier d'empreintes écrit par `2cd28190` y fait encore prouver `THEOREM FALSE`, car le numéro qui invalide ces fichiers n'avait pas été changé. L'état poussé ensuite est la version décrite, `7c583da4`, le 28 décembre à 7 h 02.

**Une recherche sans découverte ne prouve pas l'absence de défaut.** La version 5 a été examinée avec 317 énoncés faux tirés au hasard et des essais à la main. Aucun n'a été accepté. Une autre recherche y a trouvé, cinq heures plus tard, un moyen de prouver `FALSE`. Entre-temps, cette version avait été réunie aux autres corrections, et les suites de tests passaient. Elle n'a pas été poussée.

De même, la relecture des corrections réunies a trouvé une preuve de `2 = 1` que les tests ne voyaient pas. La règle que nous en tirons est la suivante. Une correction de la lecture des modules, des noms ou des empreintes ne doit être poussée qu'après une recherche faite par un autre que son auteur. Entre `33283c5c` et la version décrite, neuf causes créées par nos corrections ont été trouvées avant d'être poussées.

**Les dernières corrections ne suivent pas cette règle.** La dernière recherche s'est terminée le 27 décembre à 23 h 58 (temps universel), et ces corrections l'ont suivie. Elles modifient 29 fichiers de `src/`, dont la lecture des modules et des noms. Elles ont passé toutes les suites de tests, et un agent qui ne les avait pas écrites les a relues. Personne n'a cherché ensuite à leur faire accepter un énoncé faux. Or des corrections antérieures, testées elles aussi, avaient créé treize des 73 causes. Le contrôle fait avant l'envoi a d'ailleurs trouvé une erreur dans ces corrections : avec SANY, tlapm refusait un module publié. Elle a été réparée et testée après la relecture.

### 18.4 L'absence de découverte appuie les règles, mais non le reste de tlapm

**Pour les règles.** Deux arguments différents vont dans le même sens. Le premier est la preuve : elle exclut une erreur de raisonnement, sous les hypothèses du chapitre 17. Le second est l'absence de découverte. Il concerne aussi ce que la preuve ne couvre pas, la traduction surtout, mais il est plus faible. Les recherches placées au-dessus du trait, dans la figure 28, portaient sur la première version des règles, écrite à la main et remplacée depuis. Quatre recherches ont examiné la traduction et le vérificateur prouvé : les campagnes 4 et 5, l'un des trois audits et la dernière recherche. Aucune n'y a trouvé de théorème faux.

**Pour le reste de tlapm.** Depuis la campagne 4, chaque recherche y a trouvé au moins un défaut, et toutes sauf une au moins un énoncé faux accepté. Nous ne savons donc pas combien il en reste, et il faut supposer qu'une nouvelle recherche en trouverait. Beaucoup de ces énoncés demandent une construction particulière : des noms répétés entre modules, un sous-module, une partie nommée. D'autres se produisent dans des situations plus ordinaires : un but cité comme fait, une fonction de plusieurs arguments, un module avec un `ASSUME` nommé, étendu par deux chemins.

**Critère d'arrêt.** Aucun n'a été fixé avant les recherches. Nous proposons le suivant : deux recherches de suite sans défaut, avec SANY, sur les constructions qu'emploie une preuve avec `\EE`, c'est-à-dire `INSTANCE`, `EXTENDS`, les faits cités et `PTL`. Il n'est pas atteint. La personne qui dirige ce travail a choisi de s'arrêter là ; ce choix ne signifie pas que les recherches étaient épuisées. Une seule recherche n'a pas trouvé de théorème faux, et un défaut lui avait échappé. La dernière a trouvé cinq causes, dont quatre se montrent avec SANY.

**Ce que l'on ne peut pas conclure.**

- *Que la version décrite est sans défaut.* Nous n'en connaissons plus qui fasse accepter un énoncé faux dans un module légal. Mais toutes les recherches ont trouvé quelque chose, y compris la dernière. L'annexe F.4 donne les limites connues.
- *Que le nombre de défauts diminue.* Les recherches n'ont ni le même sujet, ni la même durée.
- *Que les preuves publiées sont fausses, ou qu'elles sont toutes valides.* Les 37 fichiers avec preuves du dépôt amont donnent les mêmes résultats avec l'amont et avec `2cd28190` (section 12.5). C'est aussi le cas de 74 des 75 modules de `tlaplus/Examples`, à une obligation près ; le dernier n'a pu être terminé avec aucune des deux versions (section 18.5). L'état `0de92468` retrouve aussi ces résultats dans les 73 modules qu'il a terminés, et la version décrite produit les mêmes obligations que lui. Nous n'y avons donc pas trouvé de preuve qui dépende d'un défaut corrigé.
- *Qu'un expert humain ne trouverait rien dans les règles.* Des modèles de langage peuvent partager les mêmes oublis, qu'ils écrivent, qu'ils prouvent ou qu'ils relisent.

### 18.5 Sur 74 modules publiés, une seule obligation avait été perdue, et elle est prouvée à nouveau

Les campagnes cherchent des énoncés faux que tlapm accepte. Cette section présente le contrôle inverse : elle établit si des preuves publiées, écrites sans connaître ce travail, sont encore acceptées. Un refus nouveau signifierait que la preuve dépendait d'un défaut corrigé, ou que la nouvelle version refuse une étape juste. La section donne les résultats, explique la seule obligation perdue, puis indique les limites de l'essai.

**Ce qui a été exécuté.** Dans la collection publique `tlaplus/Examples`, 75 modules contiennent une preuve. Nous les avons tous exécutés avec `2cd28190` et avec l'amont, y compris les plus longs, puis presque tous avec `0de92468`.

La version décrite n'a pas repris toute cette exécution. Deux contrôles la remplacent. Sur les 430 fichiers de la collection, dont les 75 modules, elle produit les mêmes obligations que `0de92468`, avec chaque analyseur. Cette comparaison a été faite sur `159af85c` ; le code n'a changé ensuite que par une réparation de la lecture avec SANY (section 18.3). Quatre modules ont aussi été exécutés avec les prouveurs, avec les mêmes résultats que `0de92468` : `EWD998_proof`, `BPConProof`, `VoteProof` et `LockHS`.

La machine était partagée, et un délai dépassé peut donc venir de la charge. Un second contrôle, qui n'en dépend pas, compare les textes que chaque version envoie aux prouveurs. Le tableau 26 donne les résultats.

| Contrôle | Amont | `2cd28190` | `0de92468` |
|---|---|---|---|
| 72 modules terminés en moins de 15 minutes | 11 881 obligations prouvées sur 11 890 | les mêmes | 11 887 sur 11 890 |
| `LamportMutex_proofs`, repris avec une limite plus longue (environ 40 minutes d'exécution) | 756 sur 786 | les mêmes | arrêté après 20 minutes : 395 prouvées, 7 échecs présents aussi en amont |
| `EWD998_proof`, repris avec une limite de 90 minutes | 788 sur 848 | 787 sur 848 | 844 sur 848 |
| `tcp_proof`, 4 540 obligations | arrêté après 15 minutes, 2 670 prouvées | arrêté faute de mémoire, 2 444 prouvées | non exécuté avec les prouveurs |
| Textes envoyés aux prouveurs | référence | identiques dans 66 modules ; un effet sur les résultats dans un seul des 9 autres | comparés dans 74 modules ; aucune différence ne fait perdre une preuve |
| Mémoire maximale des grands modules, prouveurs non lancés | référence | de 4 à 33 % de plus | dix à vingt fois moins, comme la version décrite (section 19.1) |

*Tableau 26. Les preuves de `tlaplus/Examples`, au commit `59fd4c8a`, avec l'analyseur par défaut. Sources : `code/sources/tla-examples.md`, et `code/sources/real.md` pour la dernière colonne.*

**Avec `0de92468` et la version décrite.** Les deux prouvent de nouveau l'obligation perdue d'`EWD998_proof`, et 56 autres que l'amont ne prouve pas. Dans les 72 modules courts, les trois obligations non prouvées sont dans `Quicksort`, et l'amont ne les prouve pas non plus. Les six autres échecs de l'amont sont dans `Bakery`, `Boulanger` et `SumSequence`. Ils ne montrent pas un progrès, car la machine était chargée : avec des délais plus longs, l'amont prouve les trois obligations de `Bakery` et de `Boulanger` que nous avons reprises.

La lecture des modules a été récrite entre `2cd28190` et `0de92468`. Ces résultats montrent que cette récriture n'a perdu aucune preuve dans les 73 modules terminés. Ils sont les mêmes avec les deux analyseurs.

**Les échecs.** Ceux qui sont communs à l'amont et à `2cd28190` ne viennent pas de ce travail. Ils se trouvent dans six modules, dont cinq sont exclus du contrôle automatique de la collection, le plus souvent à cause de leur durée. Dans les 72 modules de la première ligne, les neuf obligations non prouvées sont les mêmes. Dans `EWD998_proof`, 60 obligations échouent avec l'amont et avec `2cd28190`.

Trois précisions portent sur la méthode.

- *Reprises.* `PaxosCommit_proof` et `BPConProof` ont été exécutés deux fois avec `2cd28190`, car leur premier essai avait manqué de temps sur une machine très chargée. Le tableau donne le second résultat.
- *Textes envoyés.* Pour l'un des neuf modules comptés comme différents, l'outil de comparaison, modifié depuis, ne trouve plus de différence.
- *SANY.* `2cd28190` a aussi été exécutée avec SANY sur 69 modules ; six modules longs, dont `EWD998_proof` et `tcp_proof`, ont été laissés de côté. Elle s'arrête sur `LockHS`, comme l'amont ; ce défaut est corrigé depuis. Dans les 68 autres, elle n'a aucun échec qu'elle n'ait déjà avec l'analyseur par défaut. Avec SANY et les prouveurs, l'amont n'a été exécuté que sur `LockHS`.

**L'obligation perdue.** Elle se trouve à la ligne 174 d'`EWD998_proof`. Une étape précédente établit `B' = Sum(counter', Node)`. Le but, `Inv'`, contient `B' = Sum(counter, Node)'`. L'étape est donc juste si `Sum(counter', Node)` et `Sum(counter, Node)'` sont égales, ce que tlapm doit contrôler lui-même (fin de la section 12.2). Ici, la définition passe l'opérateur `+` en argument à un autre opérateur :

```tla
Sum(f, S) == FoldFunctionOnSet(+, 0, f, S)
```

`2cd28190` n'examinait pas l'opérateur passé, et ne concluait donc pas. L'étape publiée est juste ; son refus était une incomplétude de notre version. Dans ce module, `2cd28190` transmet environ 120 obligations autrement pour cette raison, et en perd une seule.

**La correction.** La version décrite examine l'opérateur à chaque emploi (section 12.2), et la ligne 174 est prouvée avec les deux analyseurs. Si une étape semblable était encore refusée, citer les définitions par `DEF` peut suffire ; ce remède a été vérifié sur un exemple réduit (`code/exemples_publies/OperatorArgument.tla`).

En préparant cette correction, nous avons trouvé deux défauts qui faisaient accepter un théorème faux par `2cd28190`. Ils sont corrigés (figure 28, ligne « Exemples publiés »).

**Ce que ce contrôle établit.** Dans ces modules, nous n'avons trouvé aucune preuve qui dépende d'un défaut corrigé. Trois limites demeurent.

- Aucune version n'a terminé `tcp_proof` avec les prouveurs. Les textes que leur envoie `2cd28190`, comparés en trois parties, sont ceux de l'amont. Les 4 540 obligations que produit `0de92468` sont aussi les mêmes qu'en amont.
- La moitié de `LamportMutex_proofs` environ n'a pas été exécutée avec `0de92468`. La version décrite n'a été exécutée avec les prouveurs que sur quatre modules de la collection.
- Une preuve qui dépendrait d'un défaut encore présent ne serait pas signalée.

**Conséquence pratique.** Si une étape prouvée en amont est refusée, citer par `DEF` les définitions concernées, puis signaler le cas.

**Conséquence pratique du chapitre 18.** Un théorème prouvé avec la version décrite est mieux appuyé que le même théorème prouvé en amont, car les défauts connus y sont corrigés ou refusés. Il n'est pas certifié. Le risque principal est un défaut encore inconnu dans la lecture des modules et des noms, la partie la plus récemment récrite, où les dernières corrections n'ont pas été attaquées. Pour une preuve qui compte, sept précautions demandent peu de travail.

1. Employer la version décrite, `7c583da4`, et non `2cd28190` ni `33283c5c`. Refaire avec `--cleanfp`, qui efface les anciennes empreintes, les preuves obtenues avec ces versions.
2. Utiliser les deux analyseurs, avec l'option `--strict`, qui signale les preuves omises ou absentes.
3. Ajouter un théorème volontairement faux dans le même contexte que le théorème principal, et contrôler son refus.
4. Garder des noms distincts entre modules étendus ensemble, et éviter les sous-modules dans les modules de preuve.
5. Donner un nom aux formules à citer, au lieu d'écrire `F!1`, surtout à travers un `INSTANCE`.
6. Lancer tlapm sur chaque module du développement. Il ne contrôle que le fichier qu'on lui donne, et tient pour vrais les théorèmes des modules étendus ou instanciés (sections 10.5 et D.2.6).
7. Lire les avertissements. tlapm en affiche un quand il choisit entre deux sens d'un même nom.

## 19. Les limites connues touchent l'usage, la théorie et la relecture

Ce chapitre réunit les limites dispersées dans les parties précédentes. Il commence par celles que l'utilisateur rencontre, continue par celles de la théorie, et finit par celles du travail lui-même.

### 19.1 Dans l'usage, le coût principal reste celui du raffinement

**Des énoncés vrais sont refusés.** Le tableau 27 donne les cas les plus courants et leur remède. L'annexe B.7 en donne d'autres.

| Situation | Remède |
|---|---|
| Le témoin est une expression, et la variable est primée dans `ENABLED` | prouver le fait pour une variable toujours égale à l'expression (section 3.4) |
| Un lemme déclare une constante avant sa variable | le répéter comme étape, pour la constante voulue |
| Le lemme suppose `[](A /\ B)`, et le corps de `\EE` contient `[]A /\ []B` | écrire le lemme avec `[]A` et `[]B` |
| `\EE h : F` et `\EE k : G` sont à éliminer ensemble | deux étapes successives |
| La formule dépasse trois millions de nœuds après expansion | aucun ; ce cas n'a pas été rencontré dans les exemples |

*Tableau 27. Énoncés vrais que les règles refusent.*

**Quelques étapes acceptées par l'amont sont refusées.** Une étape justifiée par `ENABLEDrules` sous une hypothèse d'action échoue, même si l'hypothèse est inutile (section 12.1). Le contrôle des opérateurs passés à un module constant refuse aussi ce qu'il ne reconnaît pas (section 12.2). Aucun exemple du dépôt n'est touché, mais nous n'avons pas établi de liste complète.

**Certaines organisations de modules sont refusées.** Quand le sens d'un nom n'est pas clair, la version décrite s'arrête avec un message, alors que l'amont en choisissait souvent un. Voici un exemple, où `A` et `B` déclarent chacun une constante `c`.

```tla
---- MODULE M ----
EXTENDS A, B
====
---- MODULE Main ----
EXTENDS Integers
INSTANCE M WITH c <- 5
====
```

Pour SANY, `M` a deux constantes nommées `c`, et `INSTANCE` ne remplace que la première. tlapm refuse le module `Main`, plutôt que de laisser la seconde sans valeur. L'annexe F.4.1 donne la liste de ces refus. Une preuve publiée pourrait en être touchée ; ce n'est le cas d'aucune de celles de la section 18.5.

**Certaines entrées légales ne sont pas traitées.** C'est le cas de `TAKE <<c, d>> \in S`, de `PICK` avec un tuple, et de `RECURSIVE`. Les deux premiers donnent un message clair ; `RECURSIVE` arrête tlapm. Ces limites existent en amont. Les autres arrêts connus sont corrigés, ou remplacés par un message.

**Les deux analyseurs ne sont pas équivalents.** SANY rejette 73 des 554 fichiers de théorèmes faux, le plus souvent pour une erreur de nom ou de niveau que l'analyseur par défaut laisse passer. Avec lui, tlapm refuse aussi quelques formes légales, comme un `INSTANCE` placé dans un `DEFINE` (annexe F.4.4). L'analyseur par défaut accepte davantage, y compris des modules incorrects.

**L'automatisation est limitée.** Aucun outil ne trouve la variable auxiliaire ni la correspondance. Dans le plus grand exemple, l'instantané atomique, deux modules demandent 477 et 458 obligations. D'après le rapport sur les exemples (annexe E.7), l'invariant et la preuve de chaque transition y représentent plus de 80 % du texte. Tout raffinement les demande, et `\EE` ne les simplifie pas.

**La mémoire diminue.** Le tableau 28 compare les deux versions sur trois grands modules publiés, sans lancer les prouveurs.

| Module | Amont | Version décrite |
|---|---|---|
| `VoteProof` | 28 s, 1 003 Mo | 11 s, 78 Mo |
| `BPConProof` | 179 s, 3 773 Mo | 69 s, 180 Mo |
| `LamportMutex_proofs` | 15 s, 689 Mo | 8 s, 70 Mo |

*Tableau 28. Temps de calcul et mémoire maximale de tlapm seul. Une exécution par case, sur une machine partagée ; le temps de calcul dépend moins de la charge que la durée. Résultats : `code/partie5/memoire/perf_7c583da4.tsv`.*

La cause est le calcul du *niveau* de chaque expression, qui dit si elle est une constante, un prédicat d'état, une action ou une formule temporelle. Avec chaque niveau, l'amont gardait tout le contexte de l'obligation jusqu'à la fin de l'exécution ; la version décrite l'efface après chaque étape de la préparation d'une obligation. `2cd28190` abandonnait `tcp_proof` faute de mémoire (tableau 26). Ce module est maintenant parcouru en entier, sans lancer les prouveurs, avec 399 Mo ; l'amont s'y arrête après en avoir occupé 13 583 Mo.

### 19.2 Dans la théorie, la validité des principes est prouvée, et non leur complétude

**Complétude.** Nous ne savons pas si tout raffinement vrai peut être prouvé à partir des six principes. Les constructions connues, historique, prophétie et bégaiement, sont toutes des théorèmes de la bibliothèque. La section 9.6 donne un argument favorable, et non une preuve.

**Minimalité.** Des arguments sur papier montrent que TRACE et INSERT sont tous deux indispensables ; l'annexe G.11 donne celui d'INSERT. Les règles de `\AA`, en revanche, pourraient se déduire de celles de `\EE`. Elles sont gardées par commodité, et parce que la même preuve les couvre.

**Fermeture machine.** Les exemples du dossier `7_machine_closure` prouvent dans TLAPS une formule écrite avec `\AA` et `\EE`. Le lien entre cette formule et la fermeture machine est un argument sur papier.

**Équité.** Le quiz ne porte que sur la sûreté. D'autres exemples traitent l'équité en entier, dont `DiskRefine`, `HourRefine` et `QueueLog`. L'instantané atomique ne la traite que pour sa seconde moitié.

**Valeurs.** Les principes sont prouvés pour toute interprétation des opérateurs constants. TRACE et INSERT demandent en plus les propriétés habituelles des entiers, des tuples et des fonctions. Le chapitre 16 montre que les ensembles de ZFC les ont, avec les axiomes de la bibliothèque `ZFC_in_HOL`.

### 19.3 Le travail n'a été relu par aucun expert humain

**Des modèles de langage ont tout produit et tout relu.** Dirigés par une personne, ils ont écrit le code, les preuves, les tests et ce rapport, et mené les recherches de défauts. Aucun expert humain n'a relu le code ni les énoncés. Les 328 commits, hors fusions, s'étendent du 23 décembre 2026 à 22 h 09 au 28 décembre à 4 h 53 (temps universel), soit un peu plus de quatre jours. Ce délai exclut tout recul. Les dernières corrections datent de la nuit qui a précédé l'envoi.

**Personne d'autre n'a utilisé les règles.** Les preuves publiées de `tlaplus/Examples` ont été rejouées (section 18.5), mais aucune n'emploie `\EE`. Un seul exemple dont les modules sont repris tels quels d'un autre auteur a reçu des théorèmes avec `\EE`, celui du verrou (section 7.6). Il est petit, et c'est nous qui avons écrit ces théorèmes. Aucun utilisateur extérieur n'a essayé la bibliothèque sur son propre raffinement.

**Le projet amont n'a pas été consulté.** Aucun ticket ni aucune demande de fusion n'a été déposé. Nous ignorons donc si les mainteneurs acceptent l'approche.

**Les contrôles les plus forts ne sont pas automatiques.** L'intégration continue ne refait pas les preuves Isabelle. Elle contrôle seulement que les théories et le code engendré n'ont pas changé l'un sans l'autre (section 17.4).

**L'ensemble est volumineux.** Sans ce rapport, la différence avec l'amont touche 1 189 fichiers, avec 63 573 lignes ajoutées et 8 115 retirées. Les lignes ajoutées se répartissent surtout ainsi : tests 21 248, `src/` 11 974, documents de travail 11 345, exemples 9 809, preuves Isabelle et leurs scripts 7 907, bibliothèque 1 203. Presque toutes les lignes retirées, 8 047, viennent de `src/`.

**Conséquence pratique.** Les limites d'usage ont presque toutes un remède, et les limites théoriques ne font pas accepter d'énoncé faux. Celle qui compte le plus est l'absence de relecture humaine : avant toute proposition à l'amont, une personne compétente doit lire les énoncés, la traduction, et le nouveau traitement des noms entre modules.

## 20. Les corrections servent à tous, la bibliothèque aux raffinements ; le vérificateur prouvé reste à discuter

Nous jugeons ici chaque partie séparément, car leurs qualités diffèrent. Le chapitre fixe d'abord les critères, puis présente les jugements, les coûts, un ordre de contribution et notre recommandation. Ces jugements sont des appréciations, et non des mesures.

### 20.1 Huit parties, quatre critères

Les critères sont les suivants.

- **Apport** : ce qu'un utilisateur de TLAPS peut faire de plus.
- **Coût** : la taille à entretenir et les compétences que cela demande.
- **Maturité**, sur quatre degrés. *Essai* : fonctionne sur les exemples de son auteur. *Utilisable* : documenté, testé, prudent en cas de doute. *Proposable* : prêt pour une relecture par l'amont. *Établi* : relu et utilisé par d'autres.
- **Manque** : ce qu'il faut pour atteindre le degré suivant.

Le tableau 29 les applique à chaque partie.

| Partie | Apport | Coût | Maturité | Manque |
|---|---|---|---|---|
| Petites corrections de tlapm | fort, pour tous : des théorèmes faux ne sont plus prouvés | faible, quelques lignes à quelques dizaines par défaut | proposable, une fois séparées | un ticket et un test par défaut |
| Sens des noms entre modules (`EXTENDS`, `INSTANCE`, parties nommées ; section 18.3) | fort, pour tous : les deux familles de défauts les plus nombreuses | élevé : environ 1 200 lignes ajoutées dans `src/module/m_elab.ml` seul | essai : six versions ont accepté un énoncé faux, et la septième n'a pas été attaquée | une nouvelle recherche sans découverte, puis la relecture d'un connaisseur de tlapm |
| Grandes réécritures (`ENABLED` dans une instance, remplacement par des atomes) | fort, pour tous | moyen à élevé : plusieurs centaines de lignes dans des endroits délicats | utilisable | relecture par un connaisseur de tlapm |
| Réorganisation du code commun (`e_action`, `LevelComparison`, interfaces ; section 17.3) | indirect : un code plus court, où les corrections suivantes sont plus faciles | élevé en relecture : plusieurs milliers de lignes retirées ou déplacées | utilisable | à proposer à part, et jamais en même temps que les corrections |
| Six principes et leurs pragmas | fort, pour les raffinements avec variables cachées | faible en syntaxe : aucune construction nouvelle | utilisable | avis des mainteneurs sur la forme des règles |
| Bibliothèque `Aux*` | fort : sans elle, les règles seules sont pénibles à employer | faible : 16 fichiers, 973 lignes de TLA+ | utilisable, proche de proposable | usage par d'autres, noms à discuter |
| Vérificateur prouvé et théories | indirect : l'utilisateur ne le voit pas, mais il peut croire les règles | élevé : 7 455 lignes d'Isabelle/HOL et 1 137 lignes engendrées | utilisable | contrôle automatique des preuves, relecture humaine des énoncés |
| Exemples | moyen : ils servent de modèles et de tests | moyen : 102 modules, 9 082 lignes à garder valides | utilisable | choix d'un petit nombre |

*Tableau 29. Jugement par partie. Aucune n'atteint le degré « établi ».*

L'apport « fort » des corrections repose sur la gravité des défauts, qui permettaient de prouver `FALSE`. Nous n'avons pas observé de preuve réelle qui en dépende, y compris dans les 75 modules de la section 18.5.

### 20.2 L'apport est fort pour un raffinement à variables cachées, faible ailleurs

Avant ce travail, on pouvait déjà faire un raffinement avec des variables auxiliaires. On les ajoutait à la réalisation comme des variables ordinaires, on prouvait `INSTANCE`, et l'on admettait sur papier que l'ajout était légitime. Le théorème final ne mentionnait pas `\EE`.

La version décrite apporte trois choses de plus.

1. **Le théorème voulu est énoncé et prouvé.** *Specifying Systems* écrit ainsi qu'une spécification à variables cachées en réalise une autre : `(\EE m : ...) => \EE y : ...`.
2. **La légitimité de chaque variable auxiliaire est prouvée.** L'erreur la plus dangereuse, une variable qui contraint la réalisation, devient un échec de preuve. La section 7.6 en donne un cas, que 279 obligations prouvées ne révèlent pas.
3. **Les résultats se composent.** Un raffinement transfère les propriétés de la spécification à la réalisation (section 7.4). Deux raffinements s'enchaînent aussi : dans `2_hidden_variable/Chain.tla`, le théorème `Ring => FIFO` se prouve en une ligne, avec `PTL`, à partir de deux raffinements successifs.

Certains exemples viennent de textes publiés, comme `MinMaxRefine` et `SendIntP`, tirés des articles sur les variables auxiliaires. L'instantané atomique reprend un algorithme d'Afek et de ses coauteurs, dans la version simplifiée d'un de ces articles. Il est prouvé pour des ensembles quelconques de lecteurs, d'écrivains et de valeurs. Son découpage a été adapté, et son historique garde en plus les numéros des écritures. Le registre sur deux disques ne vient d'aucun de ces textes. L'exemple du verrou est le seul où les modules d'un autre auteur sont repris sans changement (section 7.6).

L'apport est faible dans deux cas : quand la spécification n'a pas de variable interne, et quand on accepte l'argument sur papier. Il est probable que beaucoup de preuves TLAPS soient dans l'un de ces cas ; nous ne l'avons pas mesuré. `\EE` intéresserait donc une minorité d'utilisateurs, alors que les corrections les concernent tous.

### 20.3 Le coût d'entretien se concentre dans la preuve formelle

**Isabelle/HOL ou Isabelle/TLA+.** tlapm dépend déjà d'Isabelle, avec la logique d'objet Isabelle/TLA+. Celle-ci ne contient que la partie constante de TLA+, sans comportements ni logique temporelle. La justification de `\EE` demande une théorie des comportements, que nous avons écrite dans Isabelle/HOL, la logique courante d'Isabelle. Cette logique offre les suites, les types de données et le générateur de code. Le prix est une seconde logique à connaître pour l'entretien. Elle ne sert qu'au développement : l'utilisateur de tlapm n'a pas besoin d'Isabelle/HOL. L'outil lui-même n'est pas nouveau : la compilation de tlapm télécharge déjà Isabelle2025, avec les sources de HOL.

**Ce que la preuve a changé.** Elle a corrigé une condition d'`EEIntro`, trop faible dans le document qui servait de base aux règles. Quand le témoin est une variable `y`, il faut aussi que `y'` n'apparaisse pas dans l'`ENABLED` (théorème `ENABLED_intro_unsound`). Le programme de l'époque, plus strict, refusait déjà le contre-exemple. La preuve du modèle n'a trouvé aucune marque fausse. La preuve n'a donc révélé aucun défaut du programme. Son apport est ailleurs : le code à croire est passé de 2 623 à 801 lignes, et les règles ne reposent plus sur des arguments sur papier.

**Un fichier engendré.** `ee_checker.ml` ne doit pas être modifié à la main. Pour changer une règle, il faut changer la théorie, refaire la preuve, puis engendrer le fichier. C'est la garantie recherchée, et c'est aussi un obstacle pour un développeur OCaml. Un changement de version d'Isabelle peut demander de réparer des preuves.

**Une solution moins coûteuse existe.** Un vérificateur des six principes pourrait être écrit à la main. Il serait sans doute plus court que la première version : le programme engendré compte 1 137 lignes, contre 2 467 pour les huit règles d'alors. On perdrait la preuve et l'on garderait les autres avantages. Le format des certificats et la traduction seraient conservés.

**Deux analyseurs.** Chaque correction doit être testée avec les deux, et certains défauts n'existent que dans l'un. Ce coût appartient à tlapm. Il disparaîtra si SANY devient le seul analyseur, ce que prévoit le projet.

### 20.4 Un ordre de contribution, du plus utile au plus discutable

Le guide de contribution du projet dit qu'une demande de fusion massive et inattendue a très peu de chances d'être acceptée. Il demande des changements ciblés et, si possible, les tests dans une demande séparée. Un projet de règle sur les contributions assistées, non adopté, demande aussi que le premier contact soit fait par un humain, et que l'usage d'un modèle de langage soit déclaré. La proposition suivante respecte ces attentes.

1. **Des tickets**, un par défaut de l'amont, avec un exemple minimal. Ils sont utiles même si aucune correction n'est reprise. Commencer par la condition d'`ENABLEDrules` (section 12.1), la confusion de deux variables dans la recherche des faits et les définitions `LOCAL` (section 12.6).
2. **De petites corrections isolées**, le test d'abord. Par exemple : le temps d'un théorème cité dans sa propre preuve, `ENABLEDrewrites`, l'instance paramétrée décalée (ticket #385), le contrôle des opérateurs passés à un module constant.
3. **Le remplacement des formules par des atomes**, plus gros, mais qui répond à trois tickets ouverts (#310, #376, #197). Puis la forme interne d'`ENABLED` dans une instance. Le nouveau traitement des noms entre modules vient en dernier, quand une recherche indépendante n'y aura plus rien trouvé.
4. **Une discussion sur `\EE`**, ouverte par une personne, avec le quiz, l'énoncé des six principes et le théorème `checker_sound`. Elle doit porter sur la forme des règles et sur l'emploi d'Isabelle/HOL.
5. **Les règles, derrière une option expérimentale**, avec `AuxKernel`, `AuxHistory` et un exemple. Le programme engendré `ee_checker.ml` les accompagne ; les théories restent consultables hors du dépôt jusqu'au point suivant. Le reste de la bibliothèque et les autres exemples viennent ensuite.
6. **Le répertoire `verified/`**, avec une construction automatique, si la discussion du point 4 le retient.

Avant le point 2, il faut exécuter de nouveau la collection `tlaplus/Examples` avec les seules corrections proposées. La section 18.5 donne le résultat pour l'ensemble de ce travail. C'est l'essai le plus convaincant pour un mainteneur, et il a révélé un défaut que nos propres tests ne voyaient pas. La réorganisation du code commun ne figure pas dans cette liste : elle rendrait les corrections plus difficiles à relire. Les documents de travail, environ 11 000 lignes, sont dans la branche poussée, mais n'ont pas leur place dans le dépôt amont.

**Le découpage reste à faire.** Les corrections se recouvrent dans plusieurs fichiers, et elles ne s'extraient pas commit par commit. Aucune n'est donc prête à être proposée telle quelle.

**La relecture humaine a une taille connue.** Pour les règles de `\EE`, elle porte d'abord sur les 283 lignes d'énoncés Isabelle, puis sur les 801 lignes d'OCaml à croire, en commençant par la traduction. Pour le code commun, elle porte sur environ 8 800 lignes ajoutées, en commençant par `src/module/m_elab.ml`. Nous n'avons pas de base pour en estimer la durée.

**Deux prises de position publiques sont à prendre en compte.** S. Merz a écrit sur la liste de diffusion de TLA+ que TLAPS devrait un jour traiter `\EE`, et il y a donné en octobre 2026 les règles d'introduction et d'élimination. Cette position est encourageante. Il a aussi écrit, dans une discussion du projet (#263), que les ajouts critiques devraient être justifiés avec soin, par exemple par des preuves dans Isabelle/TLA+. Les nôtres sont dans Isabelle/HOL, et il faudrait demander si cela convient. Nous avons lu ces positions, sans interroger leur auteur.

### 20.5 Notre recommandation : signaler les défauts, essayer les règles, différer le vérificateur prouvé

Les conseils suivants s'adressent aux mainteneurs et à ceux qui voudraient reprendre ce travail. La section 0.5 donne notre conseil pour chaque usage de tlapm.

- **Signaler les défauts : oui, sans attendre.** Leur intérêt ne dépend pas de `\EE`, et chacun a un test ou un exemple.
- **Reprendre les petites corrections : oui, une fois isolées.** Ce travail n'est pas fait.
- **Reprendre les grandes réécritures : oui, après une relecture humaine.** Les défauts qu'elles corrigent sont réels, mais des corrections de cette taille en ont créé 19 autres. Le traitement des noms entre modules demande en plus une nouvelle recherche de défauts.
- **Utiliser les règles et la bibliothèque : oui, avec la version décrite**, pour un raffinement réel, et avec les précautions de la section 18.5. C'est l'essai qui manque le plus, et il dira si les règles conviennent à d'autres que leurs auteurs. L'exemple du verrou est un premier pas, trop petit pour en décider.
- **Proposer le vérificateur prouvé : seulement si quelqu'un accepte d'entretenir les théories.** Sans mainteneur, une preuve qui ne se reconstruit plus donne une fausse assurance. Dans ce cas, mieux vaut un petit vérificateur écrit à la main, et les théories conservées à part comme justification.
- **Reprendre tous les exemples : non.** Le quiz, un exemple par variable auxiliaire et les théorèmes faux associés suffisent.

L'essai des règles est réversible. Si elles sont abandonnées, les lemmes d'existence et le théorème final sont perdus, mais non le lemme de raffinement, qui ne contient pas `\EE`. Nous l'avons vérifié pour le quiz : isolé avec les seules définitions des trois modules `Aux*`, son lemme `Refinement` est prouvé par l'amont, avec les deux analyseurs (8 obligations, `code/controler/refinement_seul/`).

Il existe aussi une raison de ne rien reprendre autour de `\EE`. Si le projet dispose de peu de temps, consolider `INSTANCE`, `EXTENDS` et les traductions profite à plus d'utilisateurs. Les chiffres du chapitre 18 vont dans ce sens.

**Ce qui reste à faire.** Quatre travaux manquent, dans cet ordre :

1. chercher des défauts dans les dernières corrections, puis continuer jusqu'au critère de la section 18.4 ;
2. faire lire par une personne compétente les énoncés Isabelle, la traduction et le traitement des noms entre modules ;
3. isoler les petites corrections, chacune avec son test ;
4. faire refaire les preuves Isabelle par l'intégration continue, si le vérificateur prouvé est gardé.

**Ce que nous ne savons pas.** Combien de défauts restent dans le code commun, y compris parmi ceux que nos corrections ont pu créer ; si des preuves publiées en dépendent ; si les règles conviennent à un projet qui n'est pas le nôtre ; si les mainteneurs accepteront l'approche et Isabelle/HOL.

**Conséquence pratique.** La première action utile est courte : lire les énoncés de l'annexe B, faire les contrôles de 15 minutes de l'annexe D, et choisir trois défauts à signaler. La suite peut attendre le résultat de cet essai.

**Domaine de validité.** Ces jugements portent sur la version décrite. Une nouvelle recherche de défauts pourrait modifier la maturité des corrections. Elle ne changerait pas l'ordre proposé, qui commence par ce qui est petit et vérifiable.
