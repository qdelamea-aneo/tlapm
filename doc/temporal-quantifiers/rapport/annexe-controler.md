# Annexe D. Contrôler soi-même

Cette annexe permet de vérifier de façon indépendante les principales affirmations du rapport. Elle propose trois niveaux : quinze minutes, une heure, une journée. Chaque contrôle donne la commande, la sortie attendue, ce qu'il établit et ce qu'il n'établit pas.

Toutes les commandes se lancent depuis la racine du dépôt ; la section D.1 dit où le prendre. Il vaut mieux travailler dans une copie du dépôt, car certains contrôles y écrivent des fichiers que git ignore (`.tlacache/`, `test/tests.log`, `test/test_reports/`). Nous avons exécuté les commandes de cette annexe dans une telle copie, sauf `make opam-deps` et `make install` ; l'annexe E.8 dit sur quelle version chacune l'a été. Les durées, mesurées sur une machine à quatre cœurs, donnent un ordre de grandeur.

Les sorties sont conservées dans le dossier `code/controler/` de ce rapport, sauf celles de `do_tests` et de `do_soundness_tests`, dont `suites.txt` donne le résumé. Des chemins y ont été raccourcis. Le script `rejouer_d2.sh` de ce dossier refait tous les contrôles des sections D.2, D.3.3 et D.3.7. Les principales sorties obtenues avec la première version complète (`2cd28190`) sont dans le sous-dossier `sorties-2cd28190/`.

## D.1 Préparation

**Pour obtenir la version décrite**, il faut savoir qu'elle n'est pas dans le dépôt officiel de tlapm. Elle se trouve sur la branche `claude/temporal-exists-exploration` d'une copie de ce dépôt (un *fork*). Ce rapport n'en donne pas l'adresse, parce qu'elle contient le nom de son propriétaire ; il faut la demander à la personne qui a remis ce rapport. Dans la commande suivante, `ADRESSE` la désigne.

```bash
git clone --branch claude/temporal-exists-exploration ADRESSE tlapm && cd tlapm
export RAPPORT="$PWD/doc/temporal-quantifiers/rapport"
```

La branche contient aussi ce rapport, dans le dossier que désigne la variable `RAPPORT` ; plusieurs commandes l'emploient. Il a été ajouté après le commit décrit, `7c583da4`. La commande `git diff --stat 7c583da4 -- . ':!doc' ':!README.md'` n'affiche donc rien tant que le code n'a pas changé. Si elle affiche des fichiers, la branche a avancé, et les résultats peuvent différer de ceux de cette annexe.

**Pour les contrôles sur les preuves TLA+**, il faut tlapm, compilé à partir du dépôt. `DEVELOPING.md` en donne les prérequis : OCaml, Opam, Dune, Make et une connexion pour télécharger les prouveurs. Les commandes suivantes viennent de ce fichier.

```bash
make opam-deps && make opam-deps-opt && make && make install
```

Les trois niveaux ne comptent pas cette compilation. Elle télécharge environ 1,1 Go, surtout Isabelle, et occupe environ 5 Go. `make` a pris 2 min 18 s avec une connexion rapide, les dépendances d'Opam étant déjà installées.

`tlapm` doit ensuite être dans le chemin de recherche. SANY demande Java. Deux variables d'environnement font échouer `--parser sany` quand elles sont définies, avec le message `XML parsing failed: expected root element`. Il faut les supprimer :

```bash
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
```

**Pour les scripts d'analyse**, il faut Python 3.

**Pour les preuves formelles**, il faut Isabelle2025. La compilation de tlapm l'a déjà téléchargé ; il suffit de l'extraire.

```bash
mkdir -p ~/isabelle && tar xzf _build_cache/Isabelle2025_linux.tar.gz -C ~/isabelle
export ISABELLE_HOME=~/isabelle/Isabelle2025
```

Le nom de l'archive est celui de Linux. Le contrôle sur ZFC demande en plus l'entrée `ZFC_in_HOL` de l'*Archive of Formal Proofs*, la bibliothèque publique de preuves Isabelle.

## D.2 En 15 minutes : le quiz, la bibliothèque et des théorèmes faux

Ce niveau demande tlapm et Python. Les contrôles ont pris un peu plus de deux minutes au total ; le reste du temps sert aux essais du lecteur (section D.2.3). Une exécution dont une obligation échoue se termine par une pile d'appels OCaml, `tlapm ending abnormally`, et par un code de retour non nul. C'est sa fin normale.

### D.2.1 Le quiz est prouvé avec les deux analyseurs

```bash
(cd examples/temporal_quantifiers/6_combined && tlapm --strict --cleanfp QuizRefine.tla)
```

```bash
(cd examples/temporal_quantifiers/6_combined && tlapm --strict --cleanfp --parser sany QuizRefine.tla)
```

La sortie contient `[INFO]: All 54 obligations proved.`, en quelques secondes, et le code de retour est 0. L'option `--cleanfp` efface les résultats enregistrés ; toutes les obligations sont donc vraiment envoyées aux prouveurs. L'option `--strict` donne un code de retour non nul si une preuve est omise ou absente. Sans elle, un lemme sans preuve passe sans message. Lire ensuite le fichier : l'énoncé à croire est `Implements`, et les définitions sont dans `QuizLow.tla` et `QuizHigh.tla`.

### D.2.2 La preuve échoue si l'on fausse la réalisation ou si l'on retire une variable

La commande suivante permet à la réalisation d'afficher deux fois le même nombre : `x' > last` devient `x' > 0`.

```bash
cp -r examples/temporal_quantifiers/6_combined /tmp/quiz-faux
sed -i "s/x' > last/x' > 0/" /tmp/quiz-faux/QuizLow.tla
(cd /tmp/quiz-faux && tlapm --cleanfp QuizRefine.tla)
```

La sortie contient `[ERROR]: 2/54 obligations failed.`, après environ quarante secondes, car les prouveurs vont au bout de leur délai. Les deux échecs sont ceux que l'on attend dans le lemme `Refinement` : l'invariant, ligne 89, et la correspondance des pas, ligne 91.

Le module `NegQuiz` contient trois théorèmes faux, qui reprennent la correspondance des pas en retirant tour à tour chaque variable auxiliaire.

```bash
(cd examples/temporal_quantifiers/negative_controls && tlapm --cleanfp -I ../6_combined NegQuiz.tla)
```

La sortie contient `[ERROR]: 3/3 obligations failed.`, dans un temps voisin. Dans les deux cas, le refus signifie qu'aucune preuve n'a été trouvée. L'en-tête de `NegQuiz` explique pourquoi ses théorèmes sont faux.

### D.2.3 Un essai écrit par le lecteur

Le fichier suivant contient un théorème vrai et un théorème faux. Le second affirme qu'une même variable est toujours égale à `x` et toujours nulle. Il est faux dès que `x` prend une valeur non nulle.

```bash
mkdir -p /tmp/essai && cat > /tmp/essai/Essai.tla <<'FIN'
---- MODULE Essai ----
EXTENDS TLAPS
VARIABLE x

THEOREM Vrai == \EE h : [](h = x)
<1>1. x = x         OBVIOUS
<1>2. [](x = x)     BY <1>1, PTL
<1>. QED            BY <1>2, EEIntro

THEOREM Faux == \EE h : [](h = x) /\ [](h = 0)
<1>1. x = x         OBVIOUS
<1>2. [](x = x)     BY <1>1, PTL
<1>. QED            BY <1>2, EEIntro
====
FIN
```

```bash
(cd /tmp/essai && tlapm --cleanfp Essai.tla)
```

La sortie contient `[ERROR]: 1/14 obligations failed.` Le message explique le refus : avec `h <- x`, la formule `[](x = 0)` ne figure pas parmi les faits. Modifier ce fichier pour tenter de faire accepter un énoncé faux est le meilleur moyen de juger les règles.

### D.2.4 Deux théorèmes faux que l'amont prouve

```bash
(cd test/soundness_tests && tlapm --cleanfp theorem_cited_in_own_proof_time_stest.tla)
```

La sortie contient `[ERROR]: 1/8 obligations failed.` Le théorème est faux, et l'en-tête du fichier donne un contre-exemple. C'est le défaut de la section 12.3. Le lecteur qui dispose de l'amont peut lui donner le même fichier : il répond `All 8 obligations proved`.

Le second fichier prouve `FALSE` avec l'amont, sans `\EE`. La première version complète l'acceptait aussi.

```bash
cp "$RAPPORT"/code/partie3/trous/OuvertCapture.tla /tmp/essai && (cd /tmp/essai && tlapm --strict --cleanfp OuvertCapture.tla)
```

La sortie contient `[ERROR]: 1/7 obligations failed.`, avec les deux analyseurs. L'amont répond `All 7 obligations proved`.

Nous ne connaissons plus de théorème faux que la version décrite accepte dans un module légal. Ce n'est pas une garantie. Chaque recherche de défauts en a trouvé, et les dernières corrections sont sans recherche depuis (section 18.3). La première version complète passait elle aussi tous les autres contrôles de cette section qui existaient alors, et acceptait pourtant ce fichier.

### D.2.5 La bibliothèque est entièrement prouvée

```bash
(cd library && for f in Aux*_proofs.tla; do echo "$f"; tlapm --strict --cleanfp "$f" 2>&1 | grep -E 'obligations? (proved|failed)|incomplete'; done)
```

Les huit fichiers donnent `All N obligations proved`, avec N égal à 38, 37, 42, 4, 80, 29, 124 et 42, soit 396, en moins de dix secondes. Le mot `incomplete` ne doit pas apparaître : il signalerait une preuve omise ou absente. Ce contrôle établit que les théorèmes des modules `Aux*` découlent des six principes et des prouveurs de TLAPS.

Il faut encore que les énoncés cités par les utilisateurs soient ceux qui sont prouvés, et qu'aucun axiome ne soit ajouté.

```bash
python3 test/TOOLS/check_library_statements.py
```

```bash
grep -nE 'AXIOM|ASSUMPTION' library/Aux*.tla
```

Le premier script affiche `11 statements, all proved as they are stated`, puis l'ordre des preuves. La seconde commande n'affiche rien.

### D.2.6 Chaque module d'un développement doit être vérifié séparément

tlapm ne contrôle que les preuves du module qu'on lui donne (section 10.5). Le dossier `modules` contient les deux modules de cette section : `Lemmes`, dont le théorème est faux, et `Principal`, qui l'étend et en déduit `FALSE`.

```bash
cp -r "$RAPPORT"/code/confiance/modules /tmp/modules && (cd /tmp/modules && for f in Principal Lemmes; do tlapm --strict --cleanfp $f.tla 2>&1 | grep -E 'obligations? (proved|failed)'; done)
```

La première ligne est `[INFO]: All 2 obligations proved.` : le module principal est accepté, bien qu'il prouve `FALSE`. La seconde est `[ERROR]: 1/1 obligation failed.`

Pour un développement réel, il faut donc donner à tlapm tous les modules atteints par `EXTENDS` ou `INSTANCE`. La commande suivante le fait pour tous les fichiers du répertoire courant. L'option `--strict` est nécessaire, car un théorème sans preuve n'est pas compté comme un échec.

```bash
for f in *.tla; do tlapm --strict --cleanfp "$f" > "$f.log" 2>&1; echo "$? $f"; done
```

Chaque ligne doit commencer par 0. Dans le dossier `6_combined`, la commande affiche 23 lignes, toutes avec le code 0, en une minute environ ; avec `Quiz*.tla`, elle en affiche trois. Elle ne traite pas les modules placés ailleurs, dont ceux de la bibliothèque ; la section D.2.5 le fait pour les modules `Aux*`.

### D.2.7 Un ancien résultat n'est pas repris après un changement de définition

Les deux fichiers suivants contiennent le même théorème, `D' = D`. Ils diffèrent par la définition de `D`, que l'étape ne cite pas (section 10.4). Dans le premier, `D` vaut toujours 0 et le théorème est vrai. Dans le second, `D` est une variable et le théorème est faux.

```bash
mkdir -p /tmp/perime && cp "$RAPPORT"/code/confiance/cache/niveau_avant.tla /tmp/perime/Cache.tla && (cd /tmp/perime && tlapm --cleanfp Cache.tla)
```

```bash
cp "$RAPPORT"/code/confiance/cache/niveau_apres.tla /tmp/perime/Cache.tla && (cd /tmp/perime && tlapm Cache.tla)
```

La seconde commande n'a pas l'option `--cleanfp` : tlapm lit les résultats de la première. Il doit pourtant refuser le théorème. Les sorties sont `All 1 obligation proved`, puis `1/1 obligation failed`. Avec la première version complète, la seconde était `All 1 obligation proved`.

L'amont a le même genre de défaut, avec une autre paire de fichiers. Le script `code/confiance/cache/cache.sh` refait l'essai avec un tlapm donné. Il affiche le résultat du premier fichier, puis celui du second avec et sans les résultats enregistrés.

```bash
"$RAPPORT"/code/confiance/cache/cache.sh /chemin/absolu/vers/tlapm-amont leibniz
```

L'amont affiche `proved`, `proved`, `failed` : la deuxième réponse est fausse, et elle ne vient que de l'ancien résultat. La version décrite affiche `proved`, `failed`, `failed`. Ce contrôle porte sur trois paires de fichiers (`niveau`, `leibniz` et `pragma`), et non sur toutes les causes possibles. L'option `--cleanfp` rend la question sans objet.

### D.2.8 Ce que ces contrôles établissent

Ils montrent que les exemples et la bibliothèque passent, et que quelques énoncés faux sont refusés. Ils ne disent rien de la validité des règles elles-mêmes, qui est l'objet du niveau suivant.

## D.3 En une heure : les preuves formelles et tous les exemples

Ce niveau demande en plus Isabelle2025. Les commandes supposent que la variable `ISABELLE_HOME` contient son répertoire d'installation, comme en section D.1.

### D.3.1 Isabelle accepte les théories

```bash
verified/temporal_quantifiers/check.sh
```

Les trois lignes attendues commencent par `Finished TLA_EE`, `Finished TLA_EE_Checker` et `Finished TLA_EE_Proofs`, et le code de retour est 0. L'exécution a pris deux minutes et demie. Isabelle ne reconstruit pas ce qu'il a déjà construit ; l'option `-c` l'y oblige.

Ce contrôle établit que les théorèmes des chapitres 9, 15 et 16 sont acceptés par le noyau d'Isabelle. La construction échoue si un théorème principal dépend d'une preuve inachevée. Isabelle ne signale pas un axiome ajouté. Le script `check.sh` cherche donc d'abord, dans le texte des théories, les axiomes et les preuves inachevées ; il s'arrête s'il en trouve. Le lecteur peut refaire cette recherche.

```bash
grep -rnE 'sorry|axiomatization|oops' verified --include='*.thy'
```

Les cinq lignes affichées sont des commentaires, dans `Checker_Export.thy`, `Main_Results.thy` et `Main_Theorems.thy`. Aucune n'est une commande.

### D.3.2 Le programme utilisé par tlapm est celui qui est prouvé

```bash
verified/temporal_quantifiers/export.sh --check
```

La dernière ligne attendue est `export.sh: ../../src/expr/temporal_quantifiers/ee_checker.ml is what Isabelle generates`, en moins d'une minute. Le script engendre de nouveau le programme et le compare au fichier du dépôt.

Le code de retour est 0. Sans Isabelle, le script affiche `isabelle not found` et se termine avec le code 1. Un test de la section D.3.6 fait un contrôle plus faible, sans Isabelle : il compare les condensés écrits dans l'en-tête de `ee_checker.ml` avec les théories et avec le code.

### D.3.3 Les énoncés disent ce que nous annonçons

```bash
python3 verified/temporal_quantifiers/tools/trusted_statements.py --short /tmp/enonces.md
```

Le script affiche `58 statements, 283 lines` et écrit les énoncés dans le fichier. Python suffit. Aucun programme ne peut faire ce contrôle à la place du lecteur : il s'agit de juger si ces définitions sont celles de TLA+.

L'ordre conseillé est celui de la section 16.3, qui dit aussi quelles définitions le script n'imprime pas.

### D.3.4 Tous les exemples sont prouvés, et leurs variantes fausses refusées

```bash
examples/temporal_quantifiers/check.sh --threads 2
```

Le script affiche une ligne par module, qui commence par `ok` ou par `BAD`. Aucune ne doit commencer par `BAD`, et le code de retour est 0. Il traite 64 modules : 49 doivent être prouvés, et 15 contiennent des théorèmes faux, 59 en tout. L'exécution a pris dix-sept minutes. Les premiers comprennent l'exemple du verrou (section 7.6), dans `8_published_locks`. Les modules `Neg*`, à la fin, sont les plus lents, parce que les prouveurs y vont au bout de leur délai ; le script y exige exactement un échec par théorème. Il ne contrôle que le nombre d'obligations, et non les preuves omises ou absentes.

```bash
examples/temporal_quantifiers/check.sh --threads 2 --parser sany
```

Avec SANY, le résultat est le même : 64 lignes `ok` et le code 0, aussi en dix-sept minutes. Sur une machine très chargée, une ou deux obligations de `LockHS` peuvent dépasser leur délai ; il suffit alors de relancer ce module.

### D.3.5 TLC vérifie six raffinements sur de petites instances

```bash
export TLA2TOOLS="$PWD/_build/default/deps/tla2tools.jar/tla2tools.jar"
for m in MaxTLC TicketTLC CoinTLC SnapATLC SnapBTLC DiskTLC; do
  examples/temporal_quantifiers/6_combined/tlc/run.sh $m | grep -E 'No error|distinct states found'
done
```

Chaque modèle affiche `Model checking completed. No error has been found.` Les nombres d'états distincts sont 144, 315, 18, 93 064, 5 020 et 900, en une vingtaine de secondes. Les variables auxiliaires y sont des variables ordinaires. Ce contrôle est indépendant de tlapm et des règles de `\EE`. Il porte sur les raffinements, pour des instances finies.

### D.3.6 Les tests du vérificateur et de la traduction passent

Ce contrôle demande l'environnement de compilation de la section D.1.

```bash
dune build @test/ocaml/runtest --force
```

La commande exécute les tables d'exemples du vérificateur et de la traduction, puis des cas aléatoires : 5 000 pour chaque propriété de la traduction, 300 pour les autres. Elle a pris une demi-minute. La sortie compte près de 1 400 lignes et contient de nombreux avertissements attendus. Seuls comptent le code de retour 0, la ligne `146 tests, 0 failures` et les lignes de résultats, qui se terminent toutes par `WRONG 0`. La première exécution télécharge les *CommunityModules*, et demande donc une connexion.

### D.3.7 Un opérateur passé en argument est examiné

La section 12.2 donne la condition de Leibniz pour une définition qui reçoit un opérateur en argument. Un fichier de tests contient des énoncés vrais, et dix-huit autres un énoncé faux.

```bash
(cd test/fast/regression && tlapm --strict --cleanfp leibniz_operator_parameter_test.tla)
```

```bash
(cd test/soundness_tests && for f in leibniz_operator_parameter_*_stest.tla; do tlapm --cleanfp "$f" 2>&1 | grep -E 'obligations? (proved|failed)'; done)
```

La première commande affiche `All 20 obligations proved`. La seconde affiche dix-huit lignes, qui contiennent toutes `failed`, en moins de dix secondes. L'en-tête de chaque fichier explique pourquoi son théorème est faux. Le script `test/TOOLS/do_soundness_tests` de la section D.4.1 contient aussi ces fichiers.

### D.3.8 La mémoire se mesure sans lancer les prouveurs

Ce contrôle demande un clone de `tlaplus/Examples` et les *CommunityModules*. L'option `--noproving` fait préparer toutes les obligations sans les envoyer aux prouveurs. La mesure porte donc sur tlapm seul.

```bash
EXEMPLES=/chemin/vers/Examples COMMUNITY=/chemin/vers/CommunityModules/modules \
  "$RAPPORT"/code/confiance/memoire/memoire.sh byzpaxos/VoteProof ici=/chemin/absolu/vers/tlapm amont=/chemin/absolu/vers/tlapm-amont
```

Le script affiche une ligne par version. Avec la même option, nous avons mesuré 78 Mo et 11 secondes de calcul pour la version décrite, contre 1 003 Mo et 28 secondes pour l'amont. Avec `byzpaxos/BPConProof`, les nombres sont 180 Mo et 69 secondes, contre 3 773 Mo et 179 secondes. La mémoire varie peu d'une exécution à l'autre ; le temps dépend de la machine.

### D.3.9 Le coût d'une modification se mesure sur un exemple

Après un changement de définition, tlapm refait toutes les étapes qui en dépendent (section 10.4). Le script suivant copie un dossier dans un répertoire temporaire, vérifie un module, le modifie, puis le vérifie de nouveau.

```bash
"$RAPPORT"/code/confiance/cout/cout.sh /chemin/absolu/vers/tlapm examples EWD840 EWD840.tla \
  's/Controlled \\\/ Environment/Environment \\\/ Controlled/'
```

La dernière ligne attendue contient `43 reprises du fichier, 39 refaites, 0 non prouvees`, après une minute environ. Le tableau suivant donne d'autres modifications, dont aucune ne change le sens du module. Les nombres portent sur les 82 obligations de `EWD840` qui demandent un prouveur ; les sorties sont dans `code/confiance/cout/finale.txt`.

| Modification | Refaites, première version complète | Refaites, version décrite |
|---|---|---|
| aucune | 0 | 0 |
| nom d'une variable liée dans `allInactive` | 0 | 0 |
| ordre des deux parties de `Next` | 7 | 39 |
| `active[i]` devient `active[i] = TRUE` dans deux actions | 8 | 39 |
| ordre des deux éléments de `Color` | 12 | 65 |

`EWD840` est un petit module, où presque tout dépend de `Next` et de `Color`. Une estimation plus large porte sur 70 modules d'exemples et 5 430 obligations. Pour une définition prise au hasard, la première version complète refaisait en moyenne 20 % des obligations du module, et la nouvelle empreinte y ajoute environ 26 % des obligations. Pour la définition la plus utilisée, le total peut approcher la totalité. C'est un calcul sur les définitions dont chaque obligation dépend ; les preuves n'ont pas été relancées.

## D.4 En une journée : les suites complètes et une relecture

### D.4.1 Les suites de tests de tlapm

Les scripts de tests prennent tlapm dans la variable `USE_TLAPM`.

```bash
export USE_TLAPM="$(command -v tlapm)" USE_LIB=../library
```

```bash
(cd test && ./TOOLS/do_tests fast)
```

Les trois dernières lignes attendues sont `total: 369`, `success: 369` et `failure: 0`. L'exécution a pris environ dix minutes, en deux parties. Ces tests contrôlent surtout des comportements : une preuve attendue, un message, une erreur.

```bash
(cd test && ./TOOLS/do_soundness_tests soundness_tests)
```

Le script n'affiche pas de total : seul son code de retour compte, et il doit être 0. L'exécution a pris environ un quart d'heure pour les 554 fichiers, en quatre parties. Un fichier est accepté si au moins une obligation y échoue. Une ligne `known:` dans un fichier signalerait un défaut non corrigé ; aucun fichier n'en contient plus.

Pour les tests qui portent sur `\EE`, un second script contrôle aussi la raison du refus.

```bash
(cd test/soundness_tests && ./tquant_check_reasons.sh "tlapm -I ../../library")
```

Le script affiche 100 lignes qui commencent par `ok`, et son code de retour est 0, en moins d'une minute.

Avec la variable `TLAPM_PARSER_BACKEND=sany`, les trois scripts utilisent SANY, et se terminent aussi avec le code 0. SANY rejette 73 des 554 fichiers, dont 10 des 100 du troisième script, ce que ces fichiers annoncent. L'annexe E.8 dit sur quelle version chaque suite a été exécutée.

**Comparer avec l'amont.** Il faut un tlapm d'origine, obtenu en compilant le commit `342a7440` dans un second clone. Le script suivant donne à ce tlapm les fichiers de la version décrite et compte les théorèmes faux entièrement prouvés.

```bash
"$RAPPORT"/code/controler/compter_faux.sh /chemin/absolu/vers/tlapm-amont /tmp/amont.txt
```

La dernière ligne attendue est `fichiers : 553   theoremes faux entierement prouves : 182`, après un quart d'heure environ, un fichier à la fois. Le script ne traite pas le 554e fichier, placé dans un sous-dossier ; l'amont le refuse. Le second argument reçoit le résultat de chaque fichier. Un délai dépassé compte comme une preuve non trouvée ; le nombre peut donc baisser sur une machine chargée.

Ces nombres sont ceux de la section 12.5. Avec le tlapm de la version décrite, le même script compte 0 théorème faux prouvé.

### D.4.2 Des recherches aléatoires plus longues

La compilation de la section D.3.6 produit deux programmes. Leurs arguments sont le nombre de cas et la graine du générateur.

```bash
_build/default/test/ocaml/translation_test.exe 2000 5
```

```bash
_build/default/test/ocaml/property_test.exe 3000 11
```

Chaque ligne de résultat se termine par `WRONG 0`. La colonne `vacuous` compte les cas qui ne testent rien ; pour certaines propriétés, ils sont la majorité. La première commande a pris 23 secondes, et la seconde une minute et trois quarts. Elles comparent la traduction, les règles, la substitution, `INSTANCE` et `ENABLED` à un second calcul, écrit par le même auteur, sur de petits comportements. Changer la graine donne de nouveaux cas. Avec 40 000 cas, la première commande demande plus d'un quart d'heure.

### D.4.3 Les ensembles de ZFC conviennent comme valeurs

```bash
AFP=/chemin/vers/afp/thys verified/temporal_quantifiers/check_zfc.sh
```

La ligne attendue commence par `Finished TLA_EE_ZFC`, après environ cinq minutes. Ce contrôle établit le résultat de la section 16.2, avec les axiomes de `ZFC_in_HOL`.

### D.4.4 Une relecture ciblée

Le reste de la journée est mieux employé à lire qu'à exécuter. Le tableau suivant donne un ordre, du plus utile au moins utile.

| À lire | Taille | Question à se poser |
|---|---|---|
| les énoncés Isabelle | 283 lignes | ces définitions sont-elles celles de TLA+ ? |
| `ee_translate.ml` et son interface | 581 et 102 lignes | toute hypothèse est-elle transmise ? chaque opérateur garde-t-il son sens ? |
| `verified/temporal_quantifiers/proofs/README.md`, puis `p_gen.ml` | le tableau de correspondance | chaque ligne décrit-elle bien le code ? la fonction `fact_for_arguments`, qui n'y figure pas, est-elle correcte ? |
| `e_provenance.ml` et ses utilisations | 58 lignes hors tests | la marque peut-elle passer d'un fait à un autre ? |
| l'annexe F.4 | | ces constructions apparaissent-elles dans ses propres preuves ? |

### D.4.5 Ce que ces contrôles n'établissent pas

Même réussis en totalité, ils laissent ouverts les points de la section 17.4. Les tests montrent que les défauts connus sont corrigés, et non qu'il n'en reste pas. La preuve formelle suppose que la traduction est fidèle. Et l'ensemble des contrôles a été écrit par les mêmes auteurs que le code. Un essai du lecteur, comme celui de la section D.2.3, vaut donc plus que la répétition des nôtres.
