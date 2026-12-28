# 0. L'essentiel

Ce chapitre résume le rapport et peut se lire seul. Il se termine par trois parcours de lecture.

## 0.1 On peut prouver dans TLAPS un raffinement dont les variables internes sont cachées

`\EE x : F` signifie : il existe une suite de valeurs pour `x`, une par état, qui rend `F` vraie. Ce quantificateur temporel sert à cacher les variables internes d'une spécification. tlapm, le programme de preuve de TLAPS, le lisait déjà, mais n'avait aucune règle pour raisonner dessus.

L'exemple suivi dans ce rapport est un quiz. Un tableau affiche un nombre, puis l'efface, et ainsi de suite.

- La réalisation, `QuizLow`, choisit le nombre au moment de l'afficher, plus grand que le dernier affiché, `last`.
- La spécification, `QuizHigh`, le choisit avant de l'afficher et le garde dans `secret`. Elle retient dans `shown` les nombres déjà montrés, pour ne jamais en répéter un.

Toutes deux montrent la même variable `x`. L'énoncé « la réalisation satisfait la spécification » cache donc des variables des deux côtés :

```tla
THEOREM Implements ==
  (\EE last : Low(last)!Spec) => \EE shown, secret : High(shown, secret)!Spec
```

Aucune fonction de l'état de `QuizLow` ne donne `shown` et `secret`. Il faut connaître le passé pour `shown`, l'avenir pour `secret`, et un pas de plus pour le moment du choix. Trois variables auxiliaires fournissent ces informations : un historique, une prophétie et un compteur de bégaiement. La preuve du dépôt occupe un fichier de 113 lignes. tlapm affiche en quelques secondes :

```text
[INFO]: All 54 obligations proved.
```

Si l'on fausse la réalisation, en permettant d'afficher deux fois le même nombre, tlapm refuse deux obligations : l'invariant et la correspondance des pas. Les exemples du dépôt appliquent la méthode à des algorithmes plus grands, dont un registre sur deux disques et un instantané atomique. Un autre exemple reprend des modules publiés, qui relient un verrou à l'algorithme de Peterson. Il prouve avec `\EE` que les variables auxiliaires ajoutées par l'auteur n'interdisent aucun comportement du verrou, ce que les théorèmes publiés n'établissaient pas (section 7.6).

## 0.2 L'idée en cinq phrases

1. Pour prouver `\EE x : F`, on donne une valeur de `x` dans chaque état ; pour utiliser `\EE x : F`, on nomme une variable qui convient.
2. Lorsque la valeur ne dépend pas de l'état seul, on ajoute d'abord une variable auxiliaire, dont un théorème garantit l'existence.
3. Ces théorèmes forment une bibliothèque, prouvée par TLAPS à partir de six principes seulement.
4. Les six principes sont prouvés dans Isabelle à partir de la définition de `\EE` publiée par Lamport.
5. Le programme qui décide si une étape applique correctement un principe est lui aussi prouvé dans Isabelle, puis traduit automatiquement en OCaml.

## 0.3 Ce qu'il faut croire

La preuve formelle porte sur la décision d'une étape. Elle ne porte pas sur l'ensemble de tlapm. Pour accepter un théorème avec `\EE`, il faut croire :

- que la définition de `\EE` est la bonne ; le lecteur peut la lire ;
- que 801 lignes d'OCaml écrites à la main transmettent fidèlement les étapes au programme prouvé ; elles sont testées et relues, mais aucune preuve ne les couvre ;
- qu'un modèle de tlapm, prouvé dans Isabelle, correspond au code ; cela est établi par lecture, et un cas ajouté à la fin du travail manque dans ce modèle (section 16.1) ;
- que les énoncés de la bibliothèque sont ceux que TLAPS a prouvés ; un script les compare ;
- que les valeurs de TLA+ ont les propriétés supposées par la preuve formelle ; cela est prouvé pour les ensembles de ZFC (section 16.2) ;
- qu'Isabelle et le compilateur OCaml sont corrects ;
- que le reste de tlapm et ses prouveurs le sont aussi, comme pour toute preuve TLAPS. Ce reste compte environ 52 000 lignes d'OCaml, sans les prouveurs.

Le dernier point est le plus fragile. Le chapitre 17 donne la liste complète.

Une dernière condition dépend du lecteur. tlapm ne vérifie que le module qu'on lui donne : il tient pour vrais les théorèmes des modules cités par `EXTENDS` ou `INSTANCE`. Il faut donc le lancer sur chaque module du développement (section 10.5).

## 0.4 Des défauts anciens permettaient de prouver des théorèmes faux, et nos corrections en ont ajouté

En cherchant à prouver des théorèmes faux, nous avons trouvé des défauts dans les parties communes de tlapm, le plus souvent sans rapport avec `\EE`. Ils touchent surtout `ENABLED`, `INSTANCE`, ou la citation d'un théorème dans sa propre preuve. Certains permettent de prouver `FALSE`.

**Le compte.** Les recherches ont trouvé 103 causes distinctes de théorèmes faux. Deux se trouvaient dans la première version de nos règles, écrite à la main et remplacée depuis. Les 101 autres sont dans le code commun. Environ trois sur quatre existaient dans la version d'origine de tlapm, appelée *l'amont*. Les autres ont été introduites ou rendues atteignables par ce travail. Aucune ne vient des règles actuelles, du programme prouvé ou de la traduction (section 18.3).

**La version décrite.** Ce rapport décrit le commit `7c583da4`, envoyé au dépôt distant (*poussé*) le 28 décembre 2026. Chaque énoncé faux trouvé y est refusé. Sa suite de tests contient 554 théorèmes faux, et l'amont en prouve au moins 182 avec son *analyseur par défaut*, le programme de tlapm qui lit les modules. Ces tests ont été écrits à partir des défauts trouvés : le nombre ne mesure donc pas une fréquence d'erreurs.

**Nos corrections ont aussi créé des défauts.** Une version du code qui lit les noms entre modules a été poussée le 26 décembre 2026, avant la fin des recherches sur son contenu (`33283c5c`). Elle permettait de prouver `FALSE` par notre faute, alors que tous les tests passaient. Trois versions suivantes prouvaient aussi `FALSE`, et une quatrième un autre énoncé faux. Celles-ci n'ont pas été poussées.

**Aucune recherche n'a porté sur les dernières corrections.** La dernière recherche s'est terminée le 27 décembre 2026 à 23 h 58 (temps universel). Elle a trouvé cinq causes de théorèmes faux, dont quatre anciennes ; une sixième a été trouvée en corrigeant. Ces corrections ont été testées, puis relues par un agent, c'est-à-dire un modèle de langage, qui ne les avait pas écrites. Nous avons ensuite décidé d'arrêter les recherches : personne n'a essayé de faire accepter un théorème faux par ces corrections (section 18.3). Le critère d'arrêt que nous proposons n'est pas atteint (section 18.4).

**Ce que cela veut dire pour l'utilisateur.** Chaque recherche a trouvé quelque chose, y compris la dernière. L'absence de défaut n'est donc pas démontrée, et il faut supposer qu'il en reste. Une preuve qui compte demande quelques précautions, comme l'emploi de deux analyseurs : l'analyseur par défaut de tlapm, et SANY, celui de la distribution de TLA+ (fin de la section 18.5).

**Preuves existantes.** Nous n'avons trouvé aucune preuve publiée qui dépende d'un défaut corrigé. L'essai porte sur les 75 modules avec preuves de la collection publique `tlaplus/Examples`. Un état très proche de la version décrite en a terminé 73, et n'y perd aucune preuve. La version décrite produit les mêmes obligations ; quelques grands modules seulement ont été rejoués avec les prouveurs. La section 18.5 donne les nombres et les exceptions. La mémoire est dix à vingt fois plus faible qu'en amont sur trois grands modules (section 19.1).

## 0.5 Notre verdict

**Ce qui est solide.** Les règles de `\EE` ont une justification plus forte que le reste de tlapm : une preuve formelle, des tests nombreux et quatre recherches qui n'y ont trouvé aucun moyen de prouver un théorème faux. La bibliothèque est petite et complètement prouvée. Les corrections de tlapm servent à tous ses utilisateurs.

**Ce qui ne l'est pas encore.** Une preuve avec `\EE` utilise aussi le reste de tlapm, en particulier `INSTANCE` et `EXTENDS`, dont le code vient d'être récrit plusieurs fois. Elle n'est donc pas plus sûre, dans son ensemble, qu'une autre preuve faite avec cette version. Des modèles de langage, dirigés par une personne, ont produit le code, les preuves, les tests, les relectures et ce rapport. Les commits s'étendent sur un peu plus de quatre jours. Aucun expert humain n'a relu ce travail, et les mainteneurs de tlapm n'ont pas été consultés.

**Ce que cela coûte.** La preuve formelle ajoute 7 455 lignes d'Isabelle à entretenir, dans une logique que le projet n'utilise pas aujourd'hui. Une partie du code commun a aussi été réorganisée, au-delà des corrections (section 17.3).

**Pour quel usage.** Une preuve faite avec cette version est un argument sérieux, mais elle n'est pas une certification. Voici notre conseil, usage par usage.

| Usage | Cette version aujourd'hui |
|---|---|
| Essayer un raffinement avec des variables cachées | oui, avec les précautions de la fin de la section 18.5 |
| Écrire des preuves ordinaires, sans `\EE` | comme second contrôle ; garder l'amont pour le travail courant |
| Examiner une preuve existante | oui ; examiner tout refus nouveau, car la preuve dépend peut-être d'un défaut corrigé |
| Citer une preuve dans une publication | non, avant une relecture humaine |

Le deuxième conseil tient à l'état du code commun. Les défauts connus y sont corrigés ou refusés, mais une partie vient d'être récrite, et aucun mainteneur ne l'a relue.

**Ce que nous ferions.** Signaler d'abord les défauts de l'amont, un par un. Essayer ensuite les règles et la bibliothèque sur un raffinement réel, avec cette version (la section D.1 dit où la prendre). L'exemple du verrou est publié, mais petit. Cet essai est réversible : le lemme de raffinement, qui contient l'essentiel du travail, s'écrit sans `\EE`, et l'amont prouve aussi celui du quiz. Discuter enfin du vérificateur prouvé avec les mainteneurs, qui devront décider s'ils acceptent de l'entretenir.

## 0.6 Trois parcours de lecture

Les durées sont estimées à partir du nombre de mots.

**En 30 minutes environ, pour savoir si cela vaut la peine :** ce chapitre, le [chapitre 1](partie1.md#1-le-quiz--lénoncé-du-raffinement-cache-des-variables-des-deux-côtés), qui pose le problème sur le quiz, et le [chapitre 20](partie5.md#20-les-corrections-servent-à-tous-la-bibliothèque-aux-raffinements--le-vérificateur-prouvé-reste-à-discuter), qui contient notre jugement sur chaque partie.

**En 3 heures environ, pour savoir s'en servir et former son propre jugement :**

1. les chapitres [1](partie1.md#1-le-quiz--lénoncé-du-raffinement-cache-des-variables-des-deux-côtés), [2](partie1.md#2-ee-x--f-donne-à-x-une-valeur-dans-chaque-état-et-permet-de-répéter-des-états) et [3](partie1.md#3-on-raisonne-avec-ee-comme-avec-e-sous-deux-conditions), pour le sens de `\EE` et les règles ;
2. le début des chapitres 4, 5 et 6, puis le [chapitre 7](partie1.md#7-les-trois-variables-ensemble--une-preuve-courte-et-une-forme-à-recopier), pour la preuve complète ; la section 7.6 montre, sur un exemple publié, ce que `\EE` apporte ;
3. la [section 8.1](partie2.md#81-réduire-le-nombre-de-règles-réduit-ce-quil-faut-admettre), pour le choix des six principes ;
4. les sections [10.3](partie3.md#103-tlapm-naffiche-quune-petite-partie-du-contexte) et [11.2](partie3.md#112-seuls-la-traduction-et-le-vérificateur-doivent-être-corrects), pour les marques, la traduction et le vérificateur ;
5. le [chapitre 12](partie3.md#12-tlapm-prouvait-des-théorèmes-faux-sans-ee--les-défauts-trouvés-sont-corrigés-ou-refusés), pour trois théorèmes faux expliqués ;
6. la [section 16.4](partie4.md#164-la-chaîne-complète-va-de-létape-écrite-au-théorème-vrai), qui relie toutes les parties, de l'étape écrite au théorème vrai ;
7. les chapitres [17](partie5.md#17-la-base-de-confiance--peu-de-code-propre-à-ee-et-tout-le-reste-de-tlapm), 19 et 20, avec les sections 18.3, 18.4 et la fin de la section 18.5 ;
8. les contrôles de 15 minutes de l'[annexe D](annexe-controler.md).

**En entier, pour relire ou reprendre le travail :** une journée pour le texte et ses annexes, dans l'ordre des chapitres, avec le [glossaire](annexe-glossaire.md). L'[annexe B](annexe-regles.md) accompagne le chapitre 11, l'[annexe G](annexe-demonstrations.md) le chapitre 9 et l'[annexe F](annexe-trous.md) le chapitre 12. L'[annexe E](annexe-ou-trouver.md) indique les fichiers à ouvrir. Les contrôles complets de l'annexe D demandent une autre journée.

Le glossaire définit les termes que ces parcours rencontrent avant leur explication. Le [sommaire](README.md) donne accès aux chapitres et à leurs sections, et aux sections des annexes.
