# Défauts traités depuis `2cd28190`

Relevé du 28 décembre 2026, 7 h 40 (UTC). La *version décrite* est `7c583da4`, poussé le même jour à 7 h 02. C'est aussi la version que décrit le rapport. Le relevé commence avec les recherches menées sur `2cd28190`, la première version complète de ce travail. Dans `defauts.tsv`, la colonne `version_finale` donne le résultat de la version décrite.

**La dernière recherche de défauts s'est terminée le 27 décembre 2026, à 23 h 58.** Les corrections qui l'ont suivie ont été testées et relues. Elles n'ont pas été attaquées de nouveau : c'est un choix de la personne qui dirige ce travail. Une *attaque* est une recherche dont le but est de faire accepter un théorème faux par tlapm.

Les données sont dans `defauts.tsv`, une ligne par cause. Ce fichier les compte et les commente. Tous les tableaux et presque tous les nombres sont calculés à partir de `defauts.tsv` par un programme. Les recherches portent les noms de la figure 28 du rapport. Les chemins qui commencent par `ind/`, dans ce fichier et dans `defauts.tsv`, sont ceux du répertoire de travail, qui n'est pas dans le dépôt. Les exemples cités ici en entier sont dans `code/defauts/`, et les tests nommés dans la colonne `test` sont dans le dépôt.

« L'amont » est tlapm sans ce travail, au commit `342a7440`. tlapm a deux analyseurs, c'est-à-dire deux programmes qui lisent un module : le sien, dit « par défaut », et SANY, choisi par `--parser sany`.

## 1. Résultat

- Le relevé contient **167 causes distinctes**, dont **73 causes de théorèmes faux**. Les autres sont des refus à tort, des arrêts, des coûts et des défauts de documentation.
- Sur les 73, 54 existent en amont et 19 viennent de ce travail. Parmi ces dernières, 6 étaient déjà dans `2cd28190` et 13 ont été créées par une correction faite depuis.
- 59 des 73 se reproduisent avec `2cd28190`.
- **L'état poussé le 26 décembre, `33283c5c`, contient 28 de ces causes**, dont 7 viennent de ce travail : R223, L02, L03, E01, E02, E03, F01, F02, F03, F04, F05, F06, S01, S02, S03, S04, G01, G02, G03, G05, G06, G07, G08, H01, V02, V03, V04, V05. L'état poussé ensuite est la version décrite, le 28 décembre à 7 h 02 (UTC).
- **Dans la version décrite, les 73 sont corrigées ou refusées avec une erreur** : 62 corrigées, 11 refusées, 0 ouverte.
- Chaque recherche a trouvé au moins un défaut, y compris la dernière : elle a trouvé 5 causes de théorèmes faux, dont 4 anciennes. Une sixième, V06, a été trouvée en corrigeant.
- Une seule attaque n'a trouvé aucun théorème faux, celle de la 3e version du traitement des noms, et cette version en contenait un (V01, section 5.5).
- **Aucune cause n'est dans les règles de `\EE` et `\AA`, dans le vérificateur prouvé, ni dans sa traduction.**

## 2. Règle de comptage

**Une ligne est une cause**, c'est-à-dire un endroit du code et une correction. Plusieurs fichiers qui montrent la même confusion forment une ligne. Une preuve juste perdue pour la même raison n'en forme pas une autre. Quand une correction a laissé une partie de la confusion, et qu'une autre modification a été nécessaire, il y a deux lignes. Le regroupement reste un jugement ; la dernière colonne du tableau le justifie.

**Nature.** Les noms employés dans la colonne `nature` sont les suivants.

- *théorème faux* : tlapm accepte un énoncé faux, souvent `THEOREM FALSE` ;
- *énoncé mal lu* : tlapm prouve un autre énoncé que celui qui est écrit, au sens de SANY ;
- *refus ou preuve perdue* : un fichier légal ou une étape juste n'est pas accepté ;
- *arrêt* : tlapm s'arrête sur une erreur interne ;
- *coût* : temps ou mémoire ;
- *documentation ou contrôle* : texte faux ou absent, ou contrôle manquant.

**Causes comptées.** Comme au chapitre 18, une « cause de théorème faux » réunit les deux premières natures. Sept lignes de ces natures ne sont pas comptées (colonne `compte_theoreme_faux`) :

- C408 et R205 demandent l'option de mise au point `--debug rw` ;
- A02 est une obligation que l'utilisateur retire lui-même par un commentaire ;
- R231, F12, F13 et V24 ne concernent que des modules illégaux, et rien de faux n'en a été tiré.

**Origine.** La colonne `origine` a trois valeurs.

- *amont* : l'amont contient la confusion et accepte un énoncé faux qui en vient. Pour un refus ou un arrêt, l'amont le montre aussi.
- *ce travail, avant 2cd28190* : l'amont refuse les exemples connus, et `2cd28190` les accepte.
- *correction ultérieure* : la cause a été créée par une correction faite après `2cd28190`.

Pour les deux dernières, la colonne `poussé` donne le premier état poussé qui contient la cause, ou `jamais`. Trois lignes demandent une lecture attentive :

- C403 est comptée en amont : `x = x_1` y est prouvé, mais `FALSE` ne l'est qu'avec nos corrections ;
- E02 est comptée en amont, qui prouve FP5 ; la forme FP11, qui atteint `FALSE`, demande nos corrections ;
- F02 est comptée en amont, avec SANY ; ce travail l'a étendue à l'analyseur par défaut.

**État.** Il vaut pour la version décrite. *Corrigé* : tlapm lit le bon énoncé, donc l'énoncé faux échoue. *Refusé avec une erreur* : pour une partie au moins des exemples, tlapm ne sait pas lire l'énoncé comme il faut, et le dit. *Documenté* : le comportement est gardé et décrit. *Ouvert* : rien n'est fait, et `README.md` n'en parle pas comme d'une limite de cette version.

**Exécutions.** Les exemples des 73 causes comptées ont tous été exécutés avec la version décrite. Le comportement de l'amont a été exécuté pour 34 causes, celui de `2cd28190` pour 55. Le reste est repris d'un journal ou d'un rapport ; les colonnes `source_amont`, `source_2cd28190` et `version_finale` le disent pour chaque ligne.

## 3. Comptes

### 3.1 Causes de théorèmes faux, par recherche

| Recherche | Causes comptées | Amont | Ce travail, avant `2cd28190` | Correction ultérieure | Deux analyseurs | Défaut seul | SANY seul |
|---|---|---|---|---|---|---|---|
| avant la campagne 4 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| campagne 4 | 11 | 10 | 1 | 0 | 5 | 4 | 2 |
| campagne 5 | 22 | 20 | 1 | 1 | 11 | 7 | 4 |
| exemples publiés | 2 | 1 | 1 | 0 | 2 | 0 | 0 |
| mesures de mémoire | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| empreintes | 4 | 3 | 1 | 0 | 3 | 1 | 0 |
| trois audits | 6 | 3 | 0 | 3 | 3 | 1 | 2 |
| parties nommées | 4 | 4 | 0 | 0 | 0 | 1 | 3 |
| traitement des noms, 1re version | 4 | 1 | 0 | 3 | 3 | 0 | 1 |
| réunion des corrections, audit | 7 | 5 | 2 | 0 | 0 | 3 | 4 |
| traitement des noms, 2e version | 4 | 1 | 0 | 3 | 3 | 0 | 1 |
| traitement des noms, 3e version | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| réunion des corrections, relecture | 2 | 1 | 0 | 1 | 1 | 0 | 1 |
| corrections réunies | 5 | 4 | 0 | 1 | 2 | 1 | 2 |
| dernières corrections | 1 | 0 | 0 | 1 | 0 | 0 | 1 |
| **Total** | 73 | 54 | 6 | 13 | 33 | 19 | 21 |

« Défaut seul » veut dire : avec l'analyseur par défaut seulement. Une ligne à zéro est une recherche qui n'a trouvé que des refus ou des arrêts. Le « traitement des noms » est le code qui dit ce qu'un nom désigne après `EXTENDS` ou `INSTANCE`. Il a été récrit après les trois audits, et chacune des trois versions de cette refonte a été attaquée. La « réunion des corrections » rassemble des corrections faites séparément ; elle a reçu un audit, puis une relecture. L'attaque des « corrections réunies » a eu quatre participants : les règles temporelles, les noms entre modules, la lecture par SANY, et les spécifications publiées. La ligne « dernières corrections » n'est pas une attaque. Elle donne ce que les auteurs des corrections et leur relecteur ont trouvé pendant leur travail.

### 3.2 Causes de théorèmes faux, par composant

| Composant | Causes | Amont | Ce travail | Identifiants |
|---|---|---|---|---|
| noms entre modules | 24 | 12 | 12 | C401, C402, C403, C404, C405, R217, R218, R219, R220, F01, F02, F03, N01, N02, N03, N04, N09, N10, N11, N12, G07, G08, V01, V06 |
| parties nommées et étiquettes | 24 | 21 | 3 | C411, C412, R208, R209, R210, R211, R212, R213, R222, F04, F05, S01, S02, S03, S04, G01, G02, G03, G05, G06, H01, H02, V02, V03 |
| instanciation | 5 | 3 | 2 | C407, R215, R216, L02, L03 |
| empreintes | 5 | 3 | 2 | E01, E02, E03, E04, F06 |
| traduction SMT | 4 | 4 | 0 | R201, R202, R203, R204 |
| analyseur par défaut | 2 | 2 | 0 | A01, C409 |
| modules standard | 2 | 2 | 0 | C410, R221 |
| traduction Isabelle | 2 | 2 | 0 | R206, R207 |
| lecture par SANY | 2 | 2 | 0 | R214, V04 |
| faits cités | 1 | 1 | 0 | C406 |
| étapes de preuve | 1 | 1 | 0 | R223 |
| recherche des modules | 1 | 1 | 0 | V05 |
| règles de `\EE`, vérificateur, traduction | 0 | 0 | 0 |  |

Deux composants réunissent 48 causes sur 73 : les parties nommées (`F!1`, étiquettes, `@`) et les noms entre modules. Sur les 19 causes venues de ce travail, 12 sont dans les noms entre modules.

### 3.3 Toutes les lignes, par nature

| Recherche | théorème faux | énoncé mal lu | refus ou preuve perdue | arrêt | coût | documentation ou contrôle | Lignes |
|---|---|---|---|---|---|---|---|
| avant la campagne 4 | 1 | 1 | 1 | 2 | 0 | 1 | 6 |
| campagne 4 | 9 | 3 | 7 | 7 | 0 | 5 | 31 |
| campagne 5 | 15 | 9 | 10 | 4 | 1 | 2 | 41 |
| exemples publiés | 2 | 0 | 1 | 0 | 0 | 0 | 3 |
| mesures de mémoire | 0 | 0 | 0 | 0 | 2 | 0 | 2 |
| empreintes | 4 | 0 | 0 | 0 | 0 | 0 | 4 |
| trois audits | 6 | 2 | 5 | 0 | 0 | 0 | 13 |
| parties nommées | 4 | 0 | 1 | 0 | 0 | 0 | 5 |
| traitement des noms, 1re version | 4 | 0 | 4 | 0 | 0 | 0 | 8 |
| réunion des corrections, audit | 4 | 3 | 3 | 0 | 0 | 0 | 10 |
| traitement des noms, 2e version | 3 | 1 | 2 | 0 | 0 | 0 | 6 |
| traitement des noms, 3e version | 0 | 0 | 3 | 1 | 0 | 0 | 4 |
| réunion des corrections, relecture | 1 | 1 | 3 | 1 | 0 | 1 | 7 |
| corrections réunies | 3 | 2 | 3 | 5 | 0 | 6 | 19 |
| dernières corrections | 0 | 2 | 2 | 1 | 2 | 1 | 8 |
| **Total** | 56 | 24 | 45 | 21 | 5 | 16 | 167 |

### 3.4 État

| État dans `7c583da4` | Toutes les lignes | Causes comptées |
|---|---|---|
| corrigé | 136 | 62 |
| refusé avec une erreur | 15 | 11 |
| documenté | 12 | 0 |
| ouvert | 4 | 0 |

Les lignes ouvertes sont les suivantes.

| Ligne | Défaut | Nature | Origine |
|---|---|---|---|
| R231 | Une borne d'un quantificateur sur un tuple peut utiliser une variable du même quantificateur. | énoncé mal lu | amont |
| R241 | Les faits des instances occupent plus de place : `BPConProof` prend 10 % de temps et 16 % de mémoire de plus. | coût | correction ultérieure |
| V23 | L'analyseur ne ferme pas les fichiers qu'il lit. | coût | amont |
| V27 | `D!lab` est refusé quand l'étiquette est dans le domaine d'une déclaration avec un tuple, comme `\A <<a, b>> \in (lab :: S)`. | refus ou preuve perdue | amont |

### 3.5 Causes de théorèmes faux venues de ce travail

| Ligne | Cause | Commit d'origine | Poussé | Correction |
|---|---|---|---|---|
| C405 | Un sous-module qui étend un module déjà étendu reçoit une seconde copie de ses variables ; un `ENABLED` faux est prouvé. | 24 déc., entre deux états exécutés | oui, `2cd28190` | d9e3c3aa, refonte 792ae24c à 841417db |
| R216 | `I(a)!T!1` désigne l'`ASSUME` du module au lieu de la première partie du théorème. | 26 déc., entre 2 h 26 et 2cd28190 | oui, `2cd28190` | 1e625e3c |
| R218 | Un sous-module étendu est relu avec les définitions écrites après lui. | d9e3c3aa | jamais | 7513713d ; refonte 792ae24c à 841417db |
| L03 | `INSTANCE` : un prime qui vient d'une autre définition est ignoré sous `ENABLED` ou `\cdot`. | correction qui rend ces modules instanciables | oui, `2cd28190` | 081bf51f, 12e08a12 |
| E01 | Le corps d'une définition masquée est modifié avant l'envoi au prouveur (`UNCHANGED`), et l'empreinte ne le sait pas : le résultat d'une étape sert pour une autre. | 25 ou 26 déc., entre deux états exécutés | oui, `2cd28190` | e9f9da49 |
| F01 | Un nom d'un sous-module peut recevoir le sens d'une définition écrite après lui dans le module englobant. | 7513713d | oui, `33283c5c` | 792ae24c, 0e7b37d6 |
| F03 | Une variable déclarée de nouveau dans un sous-module devient une autre variable ; un `ENABLED` faux est prouvé. | 61f0f51c | oui, `33283c5c` | 792ae24c, 0e7b37d6 ; 6285f476 pour en1 |
| F06 | Les corrections de la traduction SMT et Isabelle n'invalident pas les résultats enregistrés : un ancien fichier d'empreintes fait encore prouver `THEOREM FALSE`. | 7b50d1e1, 0783f50f | oui, `33283c5c` | 727dbb91 |
| N01 | Deux déclarations de même contenu sont fusionnées dans un module et pas dans un autre ; un théorème de l'un devient un fait de l'autre. | 792ae24c | jamais | 0e7b37d6 |
| N02 | Un sous-module d'un module partagé reçoit le sens d'un sous-module de même nom. | 792ae24c | jamais | 0e7b37d6 |
| N04 | Avec SANY, les modules étendus sont pris dans l'ordre alphabétique et non dans l'ordre écrit. | 792ae24c | jamais | 0e7b37d6 |
| N09 | Dans un sous-module, une variable partagée avec le module englobant existe en deux exemplaires ; `ENABLED` est développé avant qu'ils soient réunis. | 0e7b37d6 | jamais | 841417db |
| N10 | Une hypothèse écrite après un théorème est comptée comme connue de ce théorème ; l'instance donne alors le théorème sans condition. | 0e7b37d6 | jamais | 841417db |
| N11 | L'expression donnée par `WITH` remplace la variable avant que `ENABLED` soit développé : `ENABLED (x' # x)` devient `ENABLED (0' # 0)`. | 0e7b37d6 | jamais | 841417db |
| G05 | Avec SANY, `I!D!1` écrit l'appel d'un opérateur qui contient `ENABLED` avec l'argument déjà substitué ; la substitution doit venir après `ENABLED`. | correction qui rend ces modules instanciables | oui, `2cd28190` | 0aa24920 |
| G06 | `I!G!1!1` : `INSTANCE` a remplacé un appel par la définition de l'opérateur, et la partie est cherchée dans cette définition. | correction qui rend ces modules instanciables | oui, `2cd28190` | 0aa24920 |
| H02 | Avec SANY, `J!K!U!2` cite une hypothèse W : le module instancié est cherché par son nom, et un autre module de même nom fournit W. | 6fcd3435 ou 17515065, binaires essayés | jamais | 60381d2c |
| V01 | Deux modules étendus contiennent une définition de même texte : une seule est gardée. Un sous-module qui n'étend que l'un des deux peut demander l'autre ; les unités copiées par `INSTANCE` ne désignent alors plus rien, et la définition devient la variable liée `y`. | 841417db | jamais | 0de92468 |
| V06 | Avec SANY, l'ordre d'un `EXTENDS` écrit dans un module d'un fichier jar (`--module-jar`) n'est pas lu : l'ordre alphabétique est pris, et un nom défini deux fois a le mauvais sens. | 792ae24c | jamais | 50bffe40 |

## 4. Regroupements

Une ligne réunit parfois plusieurs constats, faits par des participants différents ; la dernière colonne de `defauts.tsv` le dit. Les choix qui changent le plus les nombres sont les suivants.

- **F04, F05, S01, S02 et S03** se ressemblent : une partie d'une définition perd ce que l'instance substitue. Elles sont séparées, parce que chacune demandait une autre modification et que la correction de F04 et F05 n'a pas suffi pour les trois autres. Les réunir donnerait quatre causes de moins.
- **C405, F03 et N09** viennent toutes de deux exemplaires d'une même variable. Elles sont séparées, car trois corrections différentes les ont créées. Les réunir donnerait deux causes de moins.
- **V05, V06 et V13** ont été corrigées par le même commit, `50bffe40`. Elles sont séparées, car ce sont trois fautes différentes : l'ordre des répertoires, l'ordre d'un `EXTENDS`, et des arguments sans apostrophes. Les réunir donnerait une cause comptée de moins.
- **G03 et G06** ont reçu le même contrôle. Elles sont séparées par leur origine : l'amont accepte les fichiers de G03 et refuse ceux de G06.

## 5. Exemples des causes les plus récentes

Cette section donne un exemple pour chaque idée nouvelle, depuis la 2e version du traitement des noms. Les fichiers complets sont dans la colonne `reproducteur`.

### 5.1 Le traitement des noms, 2e version (N09 à N14)

Trois causes de théorèmes faux viennent de `0e7b37d6`, donc de nos corrections (N09, N10, N11). Elles n'ont jamais été poussées. N12 est plus ancienne.

**N09, une variable en deux exemplaires.** Un module A contient `VARIABLE x`. Dans le fichier suivant, le x de `Foo` et celui de `Bar` sont la même variable, celle de A.

```tla
EXTENDS A
Foo == x' = 1
---- MODULE U ----
EXTENDS A
Bar == x' = 2
CanBoth == ENABLED (Foo /\ Bar)
====
J == INSTANCE U WITH x <- x
```

Aucun état suivant ne donne à x les valeurs 1 et 2, donc `J!CanBoth` est faux. tlapm avait deux exemplaires de x et ne les réunissait qu'après avoir remplacé `ENABLED` par un `\E`. Il cherchait deux valeurs au lieu d'une, et prouvait `J!CanBoth`. `2cd28190` prouve aussi ce fichier avec SANY, par une cause voisine (C405).

**N10, une hypothèse placée après le théorème.** Un module A0 contient `CONSTANT c`, et A l'étend avec `ASSUME Ax == c = 1`. Le module principal étend A. Son sous-module K, qui étend seulement A0, prouve `TK == c = 1` par `Ax`. Un autre sous-module W étend K, puis A. Dans W, `Ax` arrive après `TK`, et `TK` dépend donc d'une hypothèse qui n'était pas la sienne. tlapm la croyait connue de `TK`. Avec `J == INSTANCE W WITH c <- 5`, `J!TK` donnait `5 = 1` sans condition.

**N11, une substitution faite trop tôt.** Dans `ENABLED (x' # x)`, `x'` désigne une valeur que l'on cherche. `INSTANCE ... WITH x <- 0` doit donner `\E u : u # 0`, qui est vrai. Remplacer x avant de lire `ENABLED` donne `ENABLED (0' # 0)`, qui est faux.

**N12, une définition du module englobant.** Cette cause est en amont, avec SANY. `NamesConstant0` contient `CONSTANT c`.

```tla
EXTENDS NamesConstant0
D == <<c>>
---- MODULE U ----
EXTENDS NamesConstant0
E == D
====
I == INSTANCE U WITH c <- 5
```

`I!E` doit valoir `<<5>>`, car le c de U et celui de D sont la même constante. L'amont remplaçait c dans le texte de U seulement, et prouvait `I!E = <<c>>`. TLC ne suit pas toujours cette lecture ; `code/sources/names-design.md` explique le choix.

### 5.2 Le traitement des noms, 3e version (N15 à N18)

L'attaque de cette version n'a trouvé **aucun théorème faux**. 4 lignes en viennent : un arrêt et des preuves perdues. L'arrêt venait d'un numéro employé pour deux choses : la place d'une variable liée, comme le x de `\A x \in S : P(x)`, et la place d'une déclaration du module.

Les preuves perdues concernent toutes les hypothèses. Si U contient `ASSUME c > 0` et un théorème T, `I!T` n'est vrai que si l'instance vérifie l'hypothèse. tlapm doit donc décider quelles hypothèses il connaît déjà. En exiger trop perd des preuves ; en exiger trop peu prouve `FALSE`, comme dans N10.

### 5.3 La réunion des corrections, audit (G01 à G10)

Sept de ces lignes sont des causes de théorèmes faux : G01, G02, G03, G05, G06, G07, G08. Cinq existent en amont. **Deux sont des régressions de notre travail, G05 et G06.** Elles étaient déjà dans `2cd28190` : une correction antérieure a rendu acceptables des modules que l'amont refuse, et ces modules étaient mal lus.

**G05, la partie d'un appel qui contient `ENABLED`.**

```tla
---- MODULE A ----
VARIABLE v
En(x) == ENABLED (v' # x')
D == <<En(v), 2>>
====
```

`D!1` est `En(v)`, c'est-à-dire `ENABLED (v' # v')`, qui est faux. Avec `I == INSTANCE A WITH v <- <<y>>`, `I!D!1` est faux aussi. tlapm avec SANY plaçait `<<y>>` à la place de x avant de lire `ENABLED`. Il obtenait un autre énoncé, qui est vrai, et le prouvait.

**G03 et G06, compter les parties après avoir développé.** Soit `G(Op(_)) == <<Op(5), 24>>`. Pour SANY, `G(LAMBDA y : <<6, y>>)!1!1` est 5 : `!1` donne l'appel `Op(5)`, et le second `!1` son argument. tlapm remplaçait d'abord l'appel par `<<6, 5>>`, puis lisait 6. Il refuse maintenant ce nom avec une erreur. Dans G06, c'est `INSTANCE` qui avait remplacé l'appel.

**G01, G02, G07 et G08, un nom qui en rencontre un autre.** Le module instancié et le module principal ont chacun une définition de même nom.

```tla
---- MODULE A ----
ASSUME Q == 1 = 1
G == <<Q, 2>>
====
---- MODULE Main ----
Q == 5
THEOREM (LET J == INSTANCE A IN J!G) = <<5, 2>> BY DEF Q
====
```

Dans `J!G`, Q est l'hypothèse de A. L'amont avec SANY y lisait le Q de `Main`, et prouvait cet énoncé (G07).

G10 n'a existé que treize minutes : la correction de G03 et de G06 rendait impossible de nommer une définition d'un `LET`. La suite de tests l'a montré.

### 5.4 La réunion des corrections, relecture (H01 à H06)

**H01, deux constantes de même nom.** `Left` contient `CONSTANT c`, `Right` contient aussi `CONSTANT c` et `Q == <<c, 2>>`. Dans un module qui étend les deux, le nom c désigne la constante de `Left`, et `Q!1` celle de `Right`. L'énoncé `Q!1 = c` ne peut donc pas être prouvé. L'amont le prouve. La réunion l'a montré, car nos deux séries de corrections se contredisaient sur ce point.

**H02, un module cherché par son nom.** Deux sous-modules, `A!T` et `T`, ont le même nom et une hypothèse W différente. Avec SANY, tlapm cherchait le module d'un fait par ce nom seul, et prenait le mauvais W : il prouvait `2 = 1`. Cette cause vient de nos corrections des parties nommées. **La relecture l'a trouvée dans les corrections réunies, dont toutes les suites de tests passaient.** Elle n'a pas été poussée.

H03 et H04 sont des refus de même genre. H05 est un arrêt qui existe en amont ; il est corrigé depuis `ffeadf9e`. H06 décrit des refus décidés exprès : quand un nom peut désigner deux objets, tlapm donne une erreur.

### 5.5 Les corrections réunies (V01 à V05)

**V01, une définition gardée une seule fois.** `NamesText` contient les lignes suivantes, et `NamesTextInstance` les reçoit par `INSTANCE NamesText WITH e <- 2`.

```tla
CONSTANT e
LOCAL D == 1
F == \A y \in {5} : D = y /\ e = e
```

Un module qui étend les deux a deux définitions D de même texte, et tlapm n'en garde qu'une. Un sous-module qui étend seulement `NamesTextInstance` demande celle qui n'a pas été gardée. Dans la copie de F, D ne désignait alors plus rien, et tlapm prenait la variable y à sa place : `D = y` devenait `y = y`. F, qui est faux, était prouvé, et `THEOREM FALSE` aussi.

Cette cause vient de `841417db`, la 3e version du traitement des noms. **L'attaque de cette version ne l'avait pas trouvée**, et les corrections réunies l'ont contenue de 12 h 20 à 18 h 01. Elle n'a pas été poussée.

Les quatre causes suivantes existent en amont, dans `2cd28190` et dans `33283c5c`. Elles étaient encore dans `0de92468`.

**V02, un `LET` oublié.** Avec SANY, tlapm lit les définitions avant les théorèmes.

```tla
THEOREM T == ASSUME TRUE PROVE LET h == 1 IN (h = 2) \/ TRUE
h == 2
R == T!2!1!1
THEOREM R   BY DEF R, h
```

`T!2!1!1` est la formule `h = 2`, prise dans le `LET` : elle veut dire `1 = 2`. Quand tlapm lisait R, il ne connaissait pas encore le `LET` de T, car T est de la forme `ASSUME ... PROVE`. Il prenait le h écrit plus bas, qui vaut 2, et prouvait R.

**V03, une étiquette cherchée trop loin.** Avec l'analyseur par défaut, soit `L == LET b == lab :: 1 = 1 IN lab :: 1 = 2`. Pour SANY et TLC, `L!lab` est `1 = 2`. L'étiquette de b appartient à b, et son nom est `L!:!b!lab`. tlapm cherchait aussi dans les définitions du `LET`, trouvait `1 = 1`, et prouvait `L!lab`.

**V04, une chaîne prise pour un mot-clé.** SANY transmet `OTHER` sous la forme de la chaîne `"$Other"`. tlapm lisait donc `CASE "$Other" -> 1` comme `CASE OTHER -> 1`, qui vaut 1. L'énoncé n'est pas justifié, car TLA+ ne dit pas si une chaîne est vraie.

**V05, un autre fichier que le bon.** Avec `-I i -I a`, et un module `Which` dans les deux répertoires, tlapm avec SANY lisait celui de a. Il lisait aussi un module de la bibliothèque avant celui de l'utilisateur. L'analyseur par défaut faisait cette seconde faute quand tlapm est lancé d'un autre répertoire que celui du module principal. L'ordre est maintenant le même pour les deux : le répertoire courant, les `-I` dans l'ordre donné, le répertoire du module principal, puis la bibliothèque.

**Un même participant a trouvé ces quatre causes, en lisant le code et en écrivant des fichiers à la main.** Les fichiers existants et les fichiers tirés au hasard ne contenaient pas les formes de V02 et de V03. La comparaison des deux analyseurs a montré V03.

Les autres lignes de cette attaque sont des arrêts, des refus et des messages. La principale est V07, une régression : un théorème d'une instance paramétrée ne pouvait plus être cité si son module a un `ASSUME`. `33283c5c` la contient. La même correction permet de citer un théorème temporel d'une instance paramétrée avec une variable, ce qui était impossible avant elle (sections G.13 et F.4.4 du rapport).

### 5.6 Les dernières corrections (V06, V09, V23 à V28)

Ces lignes ont été trouvées par les auteurs des corrections, par leur relecteur, ou pendant le contrôle fait avant de pousser la branche (V28). **V06 est la seule cause de théorème faux.** C'est un reste de N04 : avec SANY, l'ordre des modules d'un `EXTENDS` doit être lu dans le texte, car SANY ne le donne pas. Pour un module placé dans un fichier jar (option `--module-jar`), le texte n'était pas trouvé, et l'ordre alphabétique était pris. `0de92468` prouve ainsi un énoncé faux (`code/defauts/V06`). `33283c5c` refuse ce fichier, et cette cause n'a pas été poussée.

V28 est une régression, créée en corrigeant V05, V06 et V13. Avec SANY, tlapm refusait un module placé après le premier dans le fichier donné, si ce module étend deux modules. Cela arrêtait la lecture d'un module publié, `BufferedRandomAccessFile` (exemple `braf` de la collection). L'amont et `2cd28190` prouvent l'exemple réduit (`code/defauts/V28`). L'erreur a été corrigée avant d'être poussée.

Deux lignes sont ouvertes. V23 : l'analyseur par défaut ne ferme pas les fichiers qu'il lit. V27 : il refuse le nom d'une étiquette placée dans le domaine d'une déclaration avec un tuple.

## 6. Des corrections prouvaient `THEOREM FALSE` et ont été poussées

Les heures sont en UTC ; elles viennent de git, du journal local de la branche distante et des dates des rapports.

| Moment | Fait |
|---|---|
| 26 déc., 11 h 50 | `d9e3c3aa`, correction faite après la campagne 4 : le traitement des noms entre modules est récrit une première fois. La synthèse de la campagne note que seul son auteur l'a essayé, et qu'il faut l'attaquer en premier. |
| campagne 5 | L'attaque trouve que cette correction prouve `FALSE` avec l'analyseur par défaut (R218). |
| 17 h 51 | `7513713d` répare ce défaut par une seconde grande modification du même code. |
| 21 h 14 | `61f0f51c` accepte de nouveau un sous-module qui déclare un nom du module englobant. |
| 22 h 54 | Synthèse de la campagne 5 : 463 théorèmes faux sur 463 refusés, avec les deux analyseurs. Elle dit de `7513713d` que cette modification est grande, que seul son auteur l'a essayée, et qu'il faut l'examiner en premier. |
| 22 h 55 | Trois audits commencent sur `61f0f51c`. |
| **23 h 39** | **`33283c5c` est poussé, avant la fin des trois audits.** |
| 23 h 58 | Premier rapport : `7513713d` prouve `THEOREM FALSE` avec les deux analyseurs (F01) ; `61f0f51c` prouve un `ENABLED` faux (F03). |
| 27 déc., 0 h 04 | Deuxième rapport : les corrections SMT et Isabelle ont laissé inchangé le numéro de version des empreintes, c'est-à-dire des résultats gardés d'une exécution à l'autre. Un ancien fichier fait encore prouver `THEOREM FALSE` (F06). |
| 0 h 16 | Troisième rapport : aucun défaut dans les règles, le vérificateur ou la traduction ; un défaut plus ancien avec SANY (F04). |
| 3 h 19 | `792ae24c` remplace le traitement des noms par une nouvelle conception, dans une branche à part (1re version de la refonte). |
| 5 h 41 | L'attaque de la 1re version prouve encore `THEOREM FALSE` (N01). |
| 6 h 31 | `0e7b37d6` répare ce cas (2e version). |
| 7 h 25 | L'audit de la réunion des corrections donne sept constats, dont les deux régressions G05 et G06, présentes depuis `2cd28190`. |
| 9 h 20 | L'attaque de la 2e version prouve `THEOREM FALSE` avec les deux analyseurs (N09, N10). |
| 9 h 49 | `841417db` répare ces cas (3e version) et corrige une cause plus ancienne (N12). |
| 10 h 42 | `0aa24920` répare les constats de cet audit. |
| 12 h 20 | `9337d00b` réunit la refonte des noms et les autres corrections. |
| 12 h 40 | L'attaque de la 3e version ne trouve aucun théorème faux : 0 énoncé faux accepté sur 317. |
| 16 h | La relecture trouve un théorème faux créé par nos corrections (H02) ; `60381d2c` le répare. |
| 17 h 37 | `38ce152d` ajoute la dernière correction des noms (N16, N17, N18). |
| 18 h 01 | `0de92468` répare un `THEOREM FALSE` créé par `841417db` et présent dans les corrections réunies (V01). |
| 18 h 48 | L'attaque des corrections réunies commence sur `0de92468`, avec quatre participants. |
| 20 h 39 | Le participant qui étudie la lecture par SANY rend son rapport : V02 à V05, toutes présentes en amont. |
| 23 h 25 | Les corrections commencent, dans deux branches séparées : la lecture par SANY, et le reste. |
| 23 h 58 | Le dernier participant termine. La recherche de défauts s'arrête là. |
| 28 déc., 1 h 00 | `3cb4c75b` réunit les deux branches de corrections ; la relecture commence. |
| 1 h 22 | `159af85c`, dernier commit de la relecture. Elle a trouvé quatre défauts (V24 à V27), et aucun théorème faux dans un module légal. |
| 2 h 00 à 7 h 00 | Contrôle avant de pousser : toutes les suites de tests, la bibliothèque, les exemples et les modules publiés, avec les deux analyseurs. Il trouve un refus à tort créé par `50bffe40` (V28). |
| 4 h 29 et 4 h 53 | `1f45896c` corrige V28 ; `7c583da4` corrige le test qui l'accompagne. |
| **7 h 02** | **`7c583da4` est poussé.** Ce n'est pas la fin d'une attaque : les corrections faites depuis `0de92468` ont été testées et relues, mais non attaquées. |

L'erreur est une erreur de méthode, et pas seulement de code. Le risque était écrit dans la synthèse de la campagne 5, et l'attaque avait commencé, mais cet état a été poussé sans attendre son résultat. Les 463 tests passaient tous : ils décrivent les défauts connus, et ne disent rien de ceux qu'une correction vient de créer.

Cinq versions de suite du même code ont prouvé `FALSE` : `d9e3c3aa`, `7513713d`, `792ae24c`, `0e7b37d6` et `841417db`. Les trois dernières appartiennent à la refonte et n'ont jamais été poussées. Une attaque de `841417db` avait conclu qu'elle n'acceptait aucun énoncé faux ; une autre a trouvé V01 cinq heures plus tard. **Une attaque sans découverte ne prouve donc pas l'absence de défaut.** `0de92468`, qui corrige V01, prouvait encore un énoncé faux dû à ce code, mais non `FALSE` (V06).

La règle à en tirer est simple : ne pousser une correction de la lecture des modules, des noms ou des empreintes qu'après une attaque faite par quelqu'un d'autre que son auteur. **Les dernières corrections ne suivent pas cette règle** : elles touchent la lecture des modules et des noms, et elles ont seulement été testées et relues. Elles ont été poussées ainsi, et le lecteur doit en tenir compte. Entre `33283c5c` et `7c583da4`, rien n'a été poussé pendant 31 heures, et cela a retenu 9 causes de théorèmes faux avant leur publication.

## 7. Ce que ces nombres permettent de conclure

### 7.1 L'affirmation « sauf dans les règles » est vérifiée, avec trois réserves

Elle a été contrôlée dans tous les rapports. Aucun théorème faux ne vient des règles de `\EE` et `\AA`, du vérificateur ou de la traduction.

| Recherche | Conclusion du rapport, en anglais |
|---|---|
| campagne 4, synthèse | « None is in the rules for `\EE`/`\AA`, in the checker, or in the translation. » |
| campagne 4, traduction | « No false theorem through the translation, and no wrong translation found. » |
| campagne 4, énoncés | « No false theorem was obtained from the rules or from the Isabelle statements » |
| campagne 4, prouveurs | « No false theorem was found that comes from the `\EE` code of the branch in this angle. » |
| campagne 4, preuves aléatoires | « no false theorem accepted » |
| campagne 5, sémantique | « No false theorem accepted, no trusted statement found wrong. » |
| campagne 5, traduction | « `ee_translate.ml`: no wrong translation found, by the fuzz or by hand. » |
| campagne 5, structure | « The rule refused each time with the right reason » |
| trois audits, règles de `\EE` | « no defect was found in the six rules, the checker, the marks or the translation » |
| corrections réunies, règles temporelles | « No false theorem was found for EEIntro, EEElim, AAIntro, AAElim, EETrace or EEInsert, nor for PTL steps, with either parser. » |

Les autres rapports ne signalent aucun défaut à cet endroit. Ce n'est pas une preuve : ce n'était pas leur sujet.

Les trois réserves sont les suivantes.

- **L'affirmation porte sur les théorèmes faux.** Le vérificateur avait un défaut d'un autre genre : `EEIntro` refusait une conjonction dans une autre (A05). Sa première correction refusait cinq exemples, et une seconde a été nécessaire. Huit lignes concernent aussi la documentation ou les contrôles de cette partie (C422 à C426, R227, R228, V22).
- **Une règle correcte peut recevoir un fait faux.** C401 et C406 (campagne 4), R209 (campagne 5) et F04 (trois audits) ont un exemple où la preuve fausse passe par une étape de `\EE` ou de `\AA`.
- **La première version des règles, écrite à la main, avait deux défauts** (chapitre 18). L'affirmation concerne la version prouvée qui l'a remplacée.

L'affirmation « chaque attaque a trouvé un défaut » est vraie pour chaque recherche. « Chaque attaque a trouvé un théorème faux » ne l'est pas : celle de la 3e version du traitement des noms n'en a trouvé aucun. Elle ne l'est pas non plus pour chaque participant. Dans la dernière attaque, un seul des quatre en a trouvé après la correction de V01.

### 7.2 Ce que l'on peut dire

- Pour les règles, l'absence de découverte s'est confirmée dans quatre séries d'attaques de la version prouvée : campagne 4, campagne 5, trois audits et corrections réunies. La dernière a jugé 9 024 étapes fausses, tirées au hasard ; tlapm en a refusé 9 019, et les cinq autres étaient des erreurs du programme de contrôle. Elle s'ajoute à la preuve Isabelle, qu'elle ne remplace pas.
- La plupart des causes sont anciennes : 54 sur 73 sont en amont, et 53 s'y reproduisent telles quelles.
- Les défauts se concentrent dans la lecture des modules : noms, parties nommées, instances. Les traductions SMT et Isabelle en ont 6, tous corrigés ou refusés. Les recherches suivantes sur ces traductions n'y ont pas trouvé d'autre théorème faux.
- Aucun des énoncés faux de ce relevé n'est accepté par la version décrite.

### 7.3 Ce que l'on ne peut pas dire

- **Que tlapm converge.** Le nombre de causes par recherche ne se compare pas : les sujets, la durée et le nombre de participants diffèrent. La baisse après la campagne 5 vient aussi de recherches plus étroites.
- **Qu'il reste peu de défauts dans le code commun.** L'audit et la relecture de la réunion des corrections ont encore trouvé 6 causes de plus en amont, dans des constructions déjà examinées plusieurs fois. La dernière attaque en a trouvé quatre autres.
- **Qu'une correction améliore toujours la situation.** 13 des 19 causes venues de ce travail ont été créées par des corrections faites depuis `2cd28190`.
- **Que des tests qui passent suffisent.** La réunion des corrections passait toutes ses suites et prouvait `2 = 1` (H02), puis `FALSE` (V01).
- **Qu'une attaque sans découverte suffise.** C'est arrivé une fois, et le défaut y était (V01).
- **Que la version décrite est sûre.** La dernière attaque portait sur `0de92468`, et non sur les corrections qui l'ont suivie. Ces corrections récrivent en partie la lecture des modules. Or 13 causes de ce relevé ont été créées par des corrections. Une erreur du même genre est donc possible, et personne ne l'a cherchée.
- **Qu'une preuve existante est fausse.** Les 75 modules publiés que nous avons essayés n'en contiennent pas à notre connaissance (section 18.5 du rapport).

Le critère d'arrêt proposé au chapitre 18, deux recherches de suite sans défaut avec SANY, n'est pas atteint. Une seule attaque, celle de la 3e version du traitement des noms, n'a pas trouvé de théorème faux. Elle a trouvé un arrêt et des preuves perdues avec les deux analyseurs, et la recherche suivante a trouvé d'autres théorèmes faux. La dernière en a trouvé 5, dont 4 avec SANY. La personne qui dirige ce travail a choisi de s'arrêter là ; ce choix ne signifie pas que les recherches étaient épuisées.
