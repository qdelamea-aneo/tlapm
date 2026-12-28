# Partie III. Le traitement d'une étape de preuve par tlapm

Une règle correcte ne suffit pas : il faut aussi que l'outil l'applique à l'énoncé que l'utilisateur a écrit. Cette partie suit deux étapes de la preuve du quiz à l'intérieur de tlapm. La première, la plus détaillée, est l'élimination `<1>2 ... BY HistoryExists, EEElim`. La seconde est l'introduction finale, `BY <1>6, EEIntro`.

Le chapitre 10 décrit le trajet de toute étape de preuve, avec ou sans `\EE`. Le chapitre 11 décrit la partie propre à `\EE`. Le chapitre 12 présente des défauts de tlapm trouvés hors de `\EE`, et leur correction.

Deux versions de tlapm sont comparées : la *version décrite*, au commit `7c583da4`, et l'*amont*, la version sans ce travail, au commit `342a7440`. Un troisième état sert parfois de repère : `2cd28190`, la *première version complète* de ce travail. Les sorties reproduites sont conservées en entier dans `code/partie3/`, avec les commandes qui les produisent. L'annexe E.8 dit sur quelle version chacune a été obtenue.

## 10. Le trajet d'une étape de preuve dans tlapm

Ce chapitre montre ce qui se passe entre le texte d'une étape et la question posée à un prouveur, donc ce qu'il faut croire dans toute preuve TLAPS. Il présente l'architecture, puis l'étape suivie telle que tlapm l'affiche et telle qu'il la garde en mémoire, puis l'enregistrement des résultats. Il se termine par le traitement des modules, dont dépend le sens de chaque nom.

À partir d'ici, les couleurs des figures ont un autre sens que dans les parties I et II. Dans les figures 18 à 27, le vert désigne ce qui est prouvé, l'orange ce qu'il faut croire, le bleu-violet ce dont aucune erreur ne fait accepter un énoncé faux, et le gris est neutre. Les figures 19, 22 et 28 ont leur propre légende.

### 10.1 tlapm traduit et répartit les obligations

tlapm est écrit en OCaml, un langage fonctionnel typé. Il ne prouve presque rien lui-même : il découpe une preuve en petits énoncés, traduit chaque énoncé dans la langue d'un prouveur, puis rassemble les réponses.

Un tel énoncé est une *obligation de preuve*. Elle se compose d'un *contexte*, qui est une liste de déclarations, de définitions et de faits, et d'un *but*. L'obligation est vraie si le but est vrai dès que les hypothèses du contexte le sont.

La figure 18 présente les étapes du trajet et les répertoires du code source qui les réalisent.

![Figure 18. Le trajet d'une étape de preuve](fig/fig18-voyage.svg)

*Figure 18. Le trajet d'une étape de preuve. Le `BY` détermine laquelle des cinq branches est suivie ; s'il ne nomme aucun prouveur, tlapm essaie tour à tour un solveur SMT, Zenon et Isabelle.*

La colonne de gauche, sauf sa dernière boîte, concerne toutes les étapes.

- **Analyse.** Le texte devient un arbre, dans lequel chaque nœud est un opérateur et chaque feuille un nom ou une constante.
- **Élaboration du module.** Chaque nom est remplacé par un renvoi à sa déclaration ou à sa définition. `EXTENDS` recopie les modules étendus. `INSTANCE` crée des définitions et des théorèmes, dans lesquels les paramètres du module sont remplacés par leurs valeurs. La section 10.6 décrit ce stade.
- **Obligations.** Le programme parcourt l'arbre de la preuve et tient à jour le contexte. Il produit une obligation pour chaque feuille de la preuve et une obligation pour chaque fait cité.
- **Préparation.** Le programme choisit la méthode de preuve d'après le `BY`, puis remplace les noms utilisables par leur définition.

La colonne de droite contient les prouveurs externes. LS4, que `PTL` appelle, traite la logique temporelle propositionnelle. Pour lui, tlapm remplace chaque prédicat par un *atome*, c'est-à-dire un symbole dont seule l'identité est connue. Les solveurs SMT, Zenon et Isabelle sont les prouveurs du premier ordre ; pour eux, ce sont les formules temporelles qui deviennent des atomes. Isabelle joue deux rôles dans ce rapport : il est ici un prouveur parmi d'autres, et dans la partie IV l'outil qui prouve le vérificateur.

La boîte au cadre épais est celle de `\EE`. L'obligation y est traitée dans tlapm, sans prouveur externe.

Le tableau 13 donne le rôle et la taille des répertoires de `src/`, en lignes de fichiers `.ml`, commentaires et tests compris.

| Répertoire | Rôle | Lignes |
|---|---|---|
| `sany`, `pars` | analyse : lecture du résultat de SANY ; outils de l'analyseur par défaut | 6 189 |
| `module` | modules, sens des noms, `EXTENDS`, `INSTANCE` | 3 781 |
| `expr` | expressions : arbre, substitution, niveaux, `ENABLED`, règles pour `\EE` | 16 089 |
| `proof` | arbres de preuve et génération des obligations | 2 781 |
| `frontend` | traduction vers la logique temporelle propositionnelle et vers le premier ordre | 1 195 |
| `encode`, `type` | traduction vers les solveurs SMT, reconnaissance des types | 12 009 |
| `backend` | préparation, lancement des prouveurs, mémoire des résultats | 7 455 |
| `util`, `global`, racine de `src` | outils communs, options, programme principal | 5 877 |
| Total | | 55 376 |

*Tableau 13. Les répertoires du code source de tlapm.*

Sur ce total, les fichiers propres à `\EE` comptent 2 961 lignes, dont 1 137 pour le vérificateur engendré par Isabelle. L'amont compte 51 604 lignes. Trois fichiers contiennent l'essentiel de la lecture des modules : `src/module/m_elab.ml` (1 914 lignes), `src/module/m_scope.ml` (98 lignes) et `src/sany/sany.ml` (2 652 lignes). Depuis la première version complète, c'est aussi là que le code a le plus changé : 1 013 lignes ajoutées et 193 retirées dans le premier, 927 et 161 dans le troisième, le deuxième étant nouveau.

### 10.2 L'étape suivie produit trois obligations

La ligne 103 du module `QuizRefine` contient la justification de l'étape `<1>2`.

```tla
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY HistoryExists, EEElim
```

La commande suivante traite cette seule ligne et affiche les états successifs de chaque obligation. L'option `--cleanfp` efface d'abord les résultats enregistrés (section 10.4).

```text
tlapm --cleanfp --verbose --toolbox 103 103 QuizRefine.tla
```

tlapm annonce trois obligations. La première est l'étape elle-même. Les deux autres demandent que les faits cités, `HistoryExists` et `EEElim`, soient établis. Elles sont *triviales*, c'est-à-dire établies sans prouveur : `HistoryExists` est un théorème du contexte, et `EEElim` une définition égale à `TRUE`.

La première obligation est affichée ainsi. tlapm y écrit `High!Spec(shown, secret)` pour `High(shown, secret)!Spec`.

```text
  ASSUME NEW VARIABLE x,
         NEW VARIABLE last,
         <1>2 ,
         HistoryExists ,
         EEElim 
  PROVE  \EE shown, secret : High!Spec(shown, secret)
```

L'étape `<1>2` est un `SUFFICES`. Son obligation demande donc le but qui était en vigueur avant elle, à partir de l'énoncé auquel on veut se réduire. C'est pourquoi `<1>2` figure parmi les faits du contexte.

La préparation remplace ensuite chaque nom par ce qu'il désigne.

```text
  ASSUME NEW VARIABLE x,
         NEW VARIABLE last,
         ASSUME NEW VARIABLE h,
                H!History(x, h) 
         PROVE  \EE shown, secret : High!Spec(shown, secret) ,
         \EE h : H!History(x, h) ,
         TRUE 
  PROVE  \EE shown, secret : High!Spec(shown, secret)
```

Le premier fait dit que tout `h` qui est un historique de `x` permet de conclure. Le deuxième dit qu'un tel `h` existe. Le troisième est ce qui reste de `EEElim` : la valeur `TRUE`, sans contenu logique. C'est la forme de l'élimination donnée par le tableau 2. Il reste à contrôler les conditions de la règle.

### 10.3 tlapm n'affiche qu'une petite partie du contexte

Le texte précédent montre cinq entrées du contexte. L'obligation en contient 48 : 2 variables, 16 faits et 30 définitions. L'option `--debug tquant,tquant-all`, ajoutée par ce travail, affiche les variables et les faits avec leur statut. La figure 19 résume le contexte.

![Figure 19. Le contexte affiché et le contexte réel](fig/fig19-contexte.svg)

*Figure 19. Contexte de l'obligation de la ligne 103. En trait plein, ce que tlapm affiche ; en pointillé, ce qu'il garde sans l'afficher.*

La boîte orange est la plus importante pour la suite. L'étape `<1>1` a introduit l'hypothèse `Low(last)!Spec`. Comme cette étape a un nom, son hypothèse est masquée tant qu'on ne la cite pas, mais elle reste en vigueur. Le contexte la contient deux fois, comme hypothèse et comme contenu du nom `<1>1`. La troisième entrée de la boîte, `TRUE`, n'est qu'une place gardée par le programme.

Trois distinctions s'appliquent à un fait du contexte.

- Un fait est *utilisable* ou *masqué*. Seuls les faits utilisables sont donnés au prouveur.
- Un fait est *supposé* ou *prouvé*. Une hypothèse vient d'un `ASSUME`, y compris celui d'un `SUFFICES`, d'un `CASE`, d'un `HAVE`, d'un `PICK` ou du domaine d'un `NEW c \in S`. Un fait prouvé est un théorème, une étape antérieure, ou une formule citée que tlapm fait prouver à part. Le nom d'une étape qui suppose, comme `<1>1`, désigne au contraire l'hypothèse de cette étape.
- Un fait vaut dans l'*état courant* ou *toujours*. Dans le second cas, `PTL` a le droit de lire `F` comme `[]F`.

La première distinction se lit dans le texte de la preuve. tlapm enregistre les deux autres dans des *marques*, attachées aux nœuds de l'arbre. La marque de temps existait ; la marque « prouvé », qui traduit la phrase de la section 9.2, a été ajoutée par ce travail. Plusieurs défauts du chapitre 12 et de l'annexe F viennent d'une marque fausse ou absente.

Un cas surprend à première lecture : dans la figure 19, `<1>2` est marqué « prouvé », alors que l'obligation sert à justifier `<1>2`. C'est l'effet du `SUFFICES`. L'énoncé auquel on se réduit est établi par la suite de la preuve, et la section 16.1 montre qu'il n'y a pas de cercle.

### 10.4 Les empreintes évitent de refaire une preuve

Cette section explique comment tlapm réutilise un résultat, comment un résultat périmé a donné un théorème faux, la correction, puis son coût.

Après la réponse du prouveur, tlapm enregistre le résultat dans un fichier. La clé est une *empreinte*, c'est-à-dire un condensé de 128 bits calculé à partir de l'obligation. Une obligation dont l'empreinte est connue n'est pas envoyée une seconde fois.

Ce fichier s'appelle `fingerprints`. Il se trouve dans un répertoire propre au module, `.tlacache/<Module>.tlaps/`, et il sert d'une exécution à l'autre. Les échecs y sont enregistrés aussi.

**La précaution.** Si deux obligations différentes avaient la même empreinte, le succès de l'une serait attribué à l'autre. L'empreinte doit donc contenir tout ce dont dépend le verdict.

**Un ancien résultat a donné un théorème faux.** La difficulté vient des *définitions masquées*, c'est-à-dire utilisées dans l'étape sans être citées par `DEF`. Les prouveurs n'en voient que le nom. tlapm, en revanche, en exploite certaines propriétés. Dans l'exemple suivant, `D` est masquée.

```tla
VARIABLE y
Applique(op(_), a) == op(a)
D == Applique(LAMBDA u : 0, y)

THEOREM Fixe == D' = D   BY DEF Applique
```

`D` vaut toujours 0. tlapm le reconnaît en lisant la définition, traite `D` comme une constante, et l'étape est prouvée. Remplaçons maintenant la définition par `D == y`, sans rien changer d'autre. Le théorème devient `y' = y`, qui est faux.

La première version complète le déclarait pourtant prouvé, avec les deux analyseurs. Son empreinte ne contenait pas la définition de `D`, mais un résumé de ses propriétés. Ce résumé était le même dans les deux cas, et l'ancien succès était repris. Si l'on efface d'abord les résultats, l'étape est refusée. L'amont a un défaut de même nature : il refuse cet exemple dès le départ, mais deux autres paires de fichiers lui font reprendre un résultat périmé.

**Les définitions entières sont maintenant dans l'empreinte.** Dans la version décrite, l'empreinte contient le texte de toutes les définitions dont l'obligation dépend, citées ou non, directement ou par une autre définition. Compléter le résumé aurait suffi pour chaque exemple connu, mais aurait supposé de n'oublier aucune propriété. L'exemple ci-dessus et les deux autres paires sont alors refusés. Les fichiers écrits par une version antérieure, ou par l'amont, ne sont plus lus.

**Le coût est payé après une modification.** Tant que le module ne change pas, rien n'est refait. Quand une définition change, tlapm refait toutes les étapes qui l'utilisent, et non plus les seules étapes qui la citent. Dans `EWD840`, un exemple du dépôt dont 82 obligations demandent un prouveur, changer l'ordre des deux parties de `Next` en fait refaire 39, au lieu de 7 avec la première version complète. La section D.3.9 donne la commande et d'autres mesures.

**Les règles de `\EE` sont toujours recalculées.** Pour elles, le verdict dépend aussi des hypothèses masquées et des marques, qui ne sont pas dans l'empreinte. Nous avons choisi de ne jamais réutiliser leur résultat. Une seconde exécution de `QuizRefine.tla` le confirme : les onze réponses de LS4 et du solveur SMT sont reprises du fichier, et les huit étapes qui utilisent une règle de `\EE` sont recalculées. Les 35 autres obligations sont triviales.

**Les modules lus ne sont plus gardés.** La variable d'environnement `TLAPM_CACHE` demandait d'enregistrer les modules déjà lus, dans des fichiers `.xtla`. L'écriture échouait toujours, et la relecture n'aurait pas vu qu'un module dont ils dépendent avait changé. Cette fonction est supprimée. Si la variable vaut `gen` ou `use`, tlapm s'arrête avec un message. La variable `TLAPM_CACHE_DIR`, qui choisit le répertoire des résultats, reste utilisable.

**Conséquence pratique.** Pour une vérification définitive, lancer tlapm avec `--cleanfp`, qui efface les résultats enregistrés. Le succès ne dépend alors d'aucune exécution antérieure.

### 10.5 Une preuve ne vaut que si toute la chaîne est correcte et si chaque module est vérifié

Une étape acceptée n'est valable que si chaque maillon de la figure 18 est correct. Si l'analyse lit un autre texte, si `INSTANCE` substitue mal ou si une traduction change le sens, le prouveur donne une réponse juste à une autre question.

Cette remarque vaut pour toute preuve TLAPS, avec ou sans `\EE`. TLAPS sait faire revérifier certaines preuves par Isabelle, avec l'option `-C`. Ce contrôle ne couvre ni les preuves de LS4 ni celles des solveurs SMT, et il commence après la génération des obligations.

**tlapm ne vérifie que le module qu'on lui donne.** Il tient pour vrais les théorèmes des modules cités par `EXTENDS` ou `INSTANCE`, et il ne dit pas s'ils sont prouvés. Voici deux modules, dans deux fichiers. Le théorème du premier est faux.

```tla
---- MODULE Lemmes ----
EXTENDS Integers
THEOREM Faux == \A n \in Int : n > 0   OBVIOUS
====

---- MODULE Principal ----
EXTENDS Lemmes
THEOREM FALSE   BY Faux
====
```

Sur `Principal.tla`, tlapm affiche `All 2 obligations proved` et rend le code de sortie 0, même avec `--strict`. Seule l'exécution sur `Lemmes.tla` montre l'erreur. Le résultat est le même avec `INSTANCE`, et avec un théorème écrit sans aucune preuve. L'amont se comporte ainsi, et ce travail ne l'a pas changé. Les sous-modules écrits dans le fichier donné sont, eux, vérifiés.

**Un fichier peut remplacer un module de la bibliothèque.** tlapm cherche un module dans quatre endroits, et prend le premier fichier trouvé : le répertoire courant, les répertoires donnés par `-I`, dans leur ordre, le répertoire du fichier à vérifier, puis la bibliothèque. Les deux analyseurs suivent maintenant cet ordre. En amont, chacun avait le sien, et tlapm pouvait lire un autre fichier que celui que l'utilisateur avait en vue.

Un fichier de l'utilisateur qui porte le nom d'un module de la bibliothèque est donc lu à la place de ce module. tlapm l'annonce, par exemple pour `AuxKernel` :

```text
Warning: the module AuxKernel is read from the file ./AuxKernel.tla, which is not the module
of the library.  What it states without a proof is taken as true.
```

Ce n'est qu'un avertissement. Si ce fichier énonce `THEOREM TraceExists == FALSE`, un module qui l'étend prouve `FALSE`, et le code de sortie est 0, même avec `--strict`. Les règles `EETrace` et `EEInsert`, elles, ne se fient pas au nom du module. Elles développent les définitions et comparent le but aux deux formules de l'annexe B.6. Une autre formule est refusée.

**Conséquence pratique.** Lancer tlapm sur chaque module du développement, avec `--strict` et sans `--toolbox`, et contrôler chaque code de sortie (section D.2.6). Lire les avertissements sur les fichiers lus. Avec `--toolbox a b`, le message final ne compte que la portion demandée : les étapes hors de l'intervalle ne sont pas contrôlées, et un intervalle situé après la fin du fichier donne même `All 0 obligation proved`.

### 10.6 Un module est élaboré une seule fois, et ses noms gardent leur sens

Cette section décrit le deuxième stade de la figure 18. Elle part d'un théorème faux que l'amont accepte, puis donne les règles suivies pour les noms, pour les instances et pour les sous-modules. Elle se termine par le rôle des deux analyseurs et par la liste des modules refusés.

#### 10.6.1 L'amont prouve `2 = 1` avec trois petits modules

Les modules `Unite`, `Mesure` et `Appareil` sont trois fichiers. Le troisième contient un sous-module, nommé lui aussi `Unite`.

```text
---- MODULE Unite ----     ---- MODULE Mesure ----               ---- MODULE Appareil ----
Valeur == 1                U == INSTANCE Unite                   ---- MODULE Unite ----
====                       THEOREM ValeurUn == U!Valeur = 1      Valeur == 2
                           BY DEF U!Valeur                       ====
                           ====                                  ====
```

Le module principal étend les deux derniers.

```tla
---- MODULE TrouNom ----
EXTENDS Appareil, Mesure, TLAPS
THEOREM 2 = 1
BY ValeurUn DEF U!Valeur
====
```

Le théorème `ValeurUn` est vrai. Dans `Mesure`, le nom `Unite` désigne le fichier, et `U!Valeur` vaut 1. Mais, pour traiter `EXTENDS`, l'amont recopiait le *texte* de `Mesure` dans `TrouNom`, puis cherchait de nouveau le sens de chaque nom. Dans `TrouNom`, le nom `Unite` désigne le sous-module d'`Appareil`. `U!Valeur` y valait donc 2. `ValeurUn`, qui n'est pas prouvé une seconde fois, devenait `2 = 1`.

Aucun prouveur n'est en cause : l'énoncé a changé de sens après sa preuve. L'amont prouve toutes les obligations de `Mesure` et de `TrouNom`, avec les deux analyseurs. La version décrite, avec les deux analyseurs aussi, pose la question suivante, et la preuve échoue.

```text
ASSUME 1 = 1
PROVE  2 = 1
```

#### 10.6.2 Un nom est cherché une seule fois, là où il est écrit

*Élaborer* un module consiste à remplacer chaque nom par un renvoi à ce qu'il désigne, et chaque `INSTANCE` par les définitions et les théorèmes qu'il crée. Un renvoi est un numéro ; la section 11.3 en montre des exemples. Dans un module élaboré, un nom ne sert plus qu'à l'affichage.

La version décrite suit trois règles.

- **Un module est élaboré une seule fois, à l'endroit où il est écrit.** `EXTENDS` et `INSTANCE` recopient ensuite le résultat, et non le texte. Dans l'exemple, `U!Valeur` désigne la même définition dans `Mesure` et dans la copie que reçoit `TrouNom`.
- **Chaque déclaration, définition ou énoncé a une identité**, formée du nom de son module et d'un numéro. Si `A` et `B` étendent tous deux `Base`, un module qui étend `A` et `B` reçoit deux fois le contenu de `Base` ; l'identité permet de n'en garder qu'un exemplaire. À l'inverse, deux `CONSTANT c` écrites dans deux modules différents sont deux constantes, comme pour SANY et TLC. Le nom `c` désigne alors la première dans le module qui étend `A` et `B`, et tlapm affiche un avertissement ; la seconde n'a plus de nom à cet endroit (exemple à la section 19.1).
- **Un sous-module voit les noms définis avant lui, et non ceux qui viennent après.** La liste de ces noms est fixée à l'endroit où le sous-module est écrit.

Il reste à dire ce que désigne un nom qui a déjà un sens. La réponse est celle de SANY : le premier sens est gardé. Si `A` définit `Inv == 1` et `B` définit `Inv == 2`, alors `Inv` vaut 1 dans un module qui commence par `EXTENDS A, B`, et tlapm affiche un avertissement. L'amont prenait la dernière définition. Si le module définit lui-même `Inv` une seconde fois, c'est une erreur. Une définition `LOCAL` n'est pas visible hors de son module, et n'intervient donc pas.

#### 10.6.3 Une instance décharge les hypothèses sur ce qu'elle remplace

`INSTANCE Detail WITH c <- 2` donne les théorèmes de `Detail` avec 2 à la place de `c`. Or un théorème n'a été prouvé que sous certaines hypothèses. L'exemple suivant montre ce qui arrive si l'une d'elles est oubliée. `Reglage` contient `CONSTANT c` et `ASSUME Choix == c = 1`. `Loi` étend `Reglage` et contient `THEOREM T == c = 1 BY Choix`.

```tla
---- MODULE TrouHypothese ----
EXTENDS Reglage, TLAPS
---- MODULE Detail ----
EXTENDS Loi
====
J == INSTANCE Detail WITH c <- 2
THEOREM 2 = 1
BY J!T
====
```

La constante `c` du sous-module est celle du module principal, puisque les deux viennent de `Reglage`. L'amont savait que `Choix` est une hypothèse du module principal, et en concluait qu'il était inutile de la répéter dans `J!T`. Mais le module principal suppose `c = 1`, et non `2 = 1`. L'amont donnait donc `J!T`, c'est-à-dire `2 = 1`, sans condition, avec les deux analyseurs. La version décrite pose cette question, et la preuve échoue.

```text
ASSUME NEW CONSTANT c,
       ASSUME 2 = 1
       PROVE  2 = 1
PROVE  2 = 1
```

Le fait donné par `J!T` porte maintenant sa condition. Il est vrai, et ne sert à rien ici. On dit que l'instance *décharge* l'hypothèse : le contexte ne la suppose plus, et elle figure dans l'énoncé.

La justification tient en une ligne. Soit `H(c)` ce que le contexte suppose de `c`. La preuve du sous-module établit `T(c)` pour tout `c` qui vérifie `H(c)`. On peut donc écrire `H(2) => T(2)`, mais non `T(2)`.

La règle distingue deux cas, pour chaque constante ou variable que le sous-module partage avec le module principal.

- *L'instance la garde*, comme `J == INSTANCE Detail`. Les hypothèses sont celles du module principal, et ses théorèmes les ont déjà. `J!T` est utilisable sans condition.
- *L'instance la remplace*, comme `WITH c <- 2`. Les théorèmes de l'instance reçoivent pour conditions, après remplacement, toutes les hypothèses sur `c` qui étaient connues là où le sous-module est écrit. Les définitions du module principal qui dépendent de `c` sont remplacées elles aussi. Si le module principal contient `D == <<c>>` et le sous-module `E == D`, alors `J!E` vaut `<<2>>`. L'amont, avec SANY, prouvait `J!E = <<c>>` (`TrouDefinition`).

Une instance d'un fichier ordinaire suit la même règle : les `ASSUME` du module deviennent des conditions de ses théorèmes. `BY J!T` cite le théorème avec ses conditions, alors que `J!T`, écrit dans un énoncé, désigne la conclusion seule. Pour utiliser `J!T`, il faut donc prouver d'abord les hypothèses du module instancié, puis les citer avec lui. tlapm dispense de cette étape quand le module principal suppose déjà la même chose.

Cette règle est parfois trop prudente. Une condition est ajoutée même si la preuve du théorème ne s'en sert pas. Si elle est fausse pour la nouvelle valeur, le théorème de l'instance est inutilisable.

**Une instance peut avoir des paramètres**, comme `I(h) == INSTANCE M WITH ...` ; c'est la forme nécessaire sous un `\EE`. `BY I(y)!T` cite alors le théorème pour l'argument `y`, avec les conditions décrites plus haut. Avant les dernières corrections, cette citation n'était acceptée que si un autre fait du contexte disait déjà la même chose. La version décrite l'accepte, y compris pour un théorème temporel cité avec une variable : `BY I(h)!L, PTL` réussit avec les deux analyseurs (`code/exemples_publies/instance_parametree/`).

L'argument doit avoir un niveau permis. Un théorème `c' = c`, prouvé pour une constante `c`, est faux si l'on met une variable à sa place. SANY refuse un tel argument dès la lecture. L'analyseur par défaut ne le fait pas, et tlapm contrôle donc le niveau au moment de la citation. Ce code fait partie des dernières corrections : il est testé et relu, sans recherche de défauts depuis (section 18.3).

#### 10.6.4 Deux analyseurs lisent le texte, un seul programme l'élabore

*L'analyseur par défaut* est écrit en OCaml et fait partie de tlapm. Il lit la syntaxe et produit un arbre où les noms restent des noms. *SANY* est l'analyseur de la distribution de TLA+, écrit en Java, que TLC utilise aussi. Il contrôle la syntaxe, les noms et les niveaux. tlapm le lance, lit son résultat dans un fichier XML, et le convertit en un arbre de la même forme. Le même programme, `src/module/m_elab.ml`, élabore ensuite les deux arbres. Les règles précédentes valent donc pour les deux analyseurs.

La conversion du résultat de SANY demande trois précautions.

- **Les noms.** SANY désigne une définition par un numéro, et tlapm l'écrit par son nom. Pour les constantes, les variables et toute expression recopiée d'un autre endroit, la conversion contrôle que ce nom a bien ici le sens voulu.
- **L'ordre de `EXTENDS`.** Le fichier XML donne les modules étendus par ordre alphabétique. Or l'ordre décide du sens d'un nom que deux modules définissent. tlapm le relit donc dans le fichier source.
- **Les parties nommées.** `F!1` désigne la première partie de la définition `F`. Pour `I!F!1`, SANY donne l'expression telle qu'elle est écrite dans le module d'origine, avec les remplacements à faire. tlapm doit retrouver les définitions correspondantes de l'instance `I`.

Quand le sens n'est pas certain, tlapm s'arrête avec un message qui nomme la construction, au lieu de choisir. Le tableau 14 donne les constructions concernées. Nous avons exécuté chaque ligne ; les fichiers sont dans `code/partie3/trous/noms/refus/`.

| Construction | Analyseur par défaut | SANY |
|---|---|---|
| `EXTENDS A, B`, puis `INSTANCE K`, quand `A` et `B` ont chacun un sous-module `K` différent | refusé | refusé |
| `INSTANCE Tous WITH c <- 1`, quand `Tous` étend deux modules qui déclarent chacun `c` | refusé | refusé |
| `INSTANCE Unite`, quand `Unite` est à la fois un fichier et un sous-module d'un module étendu | refusé | accepté : c'est le sous-module |
| `DEFINE I == INSTANCE M` dans une preuve | accepté | refusé |
| `I!Couple!1`, quand cette partie appelle un opérateur qui contient `ENABLED` | accepté | refusé |

*Tableau 14. Constructions que tlapm refuse de lire, avec l'un ou l'autre analyseur.*

La dernière ligne demande une explication. Soit un module `Mod` qui déclare `v`, avec les deux définitions suivantes.

```tla
Peut(e) == ENABLED (v' # e')
Couple == <<Peut(v), 1>>
```

Avec `I == INSTANCE Mod WITH v <- y`, la partie `I!Couple!1` est `Peut(v)`, c'est-à-dire `ENABLED (v' # v')`, qui est fausse. SANY donne l'appel `Peut(v)` et le remplacement de `v` par `y`. Écrire l'argument `y` à la place de `v` dans cet appel donnerait une autre formule. En effet, `ENABLED` cherche une nouvelle valeur pour `v`, mais ne touche pas à `y'` : la formule deviendrait « il existe une valeur différente de `y'` », qui est vraie. Avec SANY, la première version complète faisait cette erreur, et prouvait `I!Couple!1`. La version décrite refuse le nom ; l'analyseur par défaut, qui remplace dans la définition entière, prouve la bonne formule.

Avec SANY, une partie nommée est aussi refusée quand elle mentionne une constante ou une variable dont le nom désigne ici autre chose. L'annexe F.4.1 donne une liste plus complète des refus, avec le remède pour chacun ; le plus souvent, il suffit de changer un nom.

SANY rejette en outre des modules illégaux que l'analyseur par défaut accepte (section 19.1). À l'inverse, les définitions `RECURSIVE` d'un module arrêtent tlapm avec les deux.

#### 10.6.5 Une erreur de nom échappe à tous les contrôles suivants

Les contrôles qui suivent l'élaboration ne peuvent pas détecter ces erreurs. Un prouveur reçoit une formule déjà fausse, et répond juste. Le vérificateur de `\EE` reçoit un fait marqué « prouvé » et le croit (section 11.3). Le noyau d'Isabelle, avec l'option `-C`, contrôle l'obligation qu'on lui donne, et non le texte dont elle vient. C'est pourquoi ce stade doit être correct par lui-même.

Il n'est pas prouvé. Six états successifs de ce code, écrits pendant ce travail, ont accepté un énoncé faux. Les cinq premiers prouvaient `FALSE` ; la section 18.3 en donne un exemple. Le sixième, l'état de la dernière recherche (`0de92468`), se trompait seulement avec SANY, pour un module placé dans un fichier jar (option `--module-jar`). La version décrite corrige ces défauts, sans recherche de défauts depuis (section 18.3). L'appui actuel se compose des tests de théorèmes faux (section 12.5) et de deux tests aléatoires, qui tirent des familles de modules et les comparent avec un modèle des règles écrit à part. `test/ocaml/names_test.ml` contrôle le sens de chaque nom, et `test/ocaml/facts_test.ml` les hypothèses des théorèmes d'une instance. Ils ne contiennent que des constantes ; les variables et `ENABLED` ont été essayés avec d'autres programmes, qui ne font pas partie du dépôt.

**Conséquence pratique.** Donner des noms distincts aux définitions, aux hypothèses et aux modules que l'on étend ensemble : on évite ainsi les avertissements et les refus. Après un `INSTANCE ... WITH` qui remplace une constante, lire dans l'obligation affichée les conditions du théorème cité.

**Domaine de validité.** Cette section décrit les modules, et non les prouveurs. Elle ne traite pas des opérateurs que l'on passe à une instance, qui ont une condition supplémentaire (section 12.2).

## 11. Une étape sur `\EE` est décidée par un vérificateur prouvé

Ce chapitre montre quelles parties du programme doivent être correctes pour que tlapm n'accepte que des conséquences des six principes, et lesquelles peuvent être fausses sans danger. Il suit l'ordre du traitement : le déclenchement de la règle, les trois programmes, la traduction, la décision. Il se termine par deux refus et par le sort de `\EE` dans les autres prouveurs.

### 11.1 Un pragma déclenche la règle

Un *pragma* comme `EEElim` (section 3.1) est une définition du module `TLAPS`, dont la valeur est `TRUE` : la citer n'apporte aucune hypothèse.

```text
EEElim == TRUE  (*{ by (prover:"eeelim") }*)
```

Le commentaire entre accolades la distingue d'une définition ordinaire. Il indique à tlapm de confier l'étape à la méthode `eeelim`, et à elle seule. C'est pourquoi une étape qui demande à la fois de l'arithmétique et une règle de `\EE` doit être coupée en deux. `PTL`, `SMT` et `ExpandENABLED` sont définis de la même façon.

### 11.2 Seuls la traduction et le vérificateur doivent être corrects

La figure 20 présente les trois programmes, avec la conséquence d'une erreur dans chacun.

![Figure 20. Traduction, recherche et vérificateur](fig/fig20-verificateur.svg)

*Figure 20. Les programmes qui traitent une étape. Les tailles sont en lignes de fichier.*

La *traduction* transforme les formules de l'obligation en *termes*. Ce sont des arbres beaucoup plus simples que ceux de tlapm, avec seize sortes de nœuds seulement. Une erreur de traduction peut faire accepter une étape fausse. Il faut donc croire à ce programme, qui n'est pas prouvé. Il a été relu, puis testé sur deux séries de 60 000 cas tirés au hasard (`test/ocaml/translation_test.ml`). Pour chaque cas, le test calcule la valeur d'une formule et celle de sa traduction dans un petit modèle, et les compare. Dans la première série, 54 954 cas concordent et 5 046 sont refusés par la traduction, donc non comparés. Aucune des deux séries n'a montré d'écart. Ces deux séries datent d'un état antérieur, dont la traduction ne diffère que par un message d'erreur (annexe E.8).

La *recherche* propose une application de la règle. Pour `EEIntro`, elle propose le témoin. Elle essaie des rapprochements entre le but et les faits, et abandonne après 20 000 essais. Sa réponse est un *certificat* : le nom d'une règle et, s'il y a lieu, les témoins proposés.

Le *vérificateur* reçoit l'obligation et le certificat, et répond par oui ou par non. Il est défini dans Isabelle, prouvé correct, puis traduit en OCaml par Isabelle. Le chapitre 15 décrit cette preuve.

La recherche n'a pas besoin d'être correcte. Si elle propose un mauvais témoin, le vérificateur le rejette. Le pire effet d'une erreur est donc le refus d'une étape vraie.

Cette séparation se lit dans la fonction qui traite une étape, reproduite sans modification.

```ocaml
let kernel_rule (rq : Ee_search.request) (sq : sequent) : verdict =
  let view = Ee_translate.view sq in
  let obligation = Ee_translate.obligation view in
  let (certificate, gave_up) =
    try (Ee_search.find rq obligation, false)
    with Ee_search.Gave_up -> (None, true) in
  match certificate with
  | Some rule when C.check rule obligation ->
      Accepted (Ee_explain.acceptance view rule)
  | Some _ | None ->
      Refused (Ee_explain.refusal rq ~gave_up view)
```

`sq` est l'obligation de tlapm, `rq` la règle demandée, et `C` le module engendré par Isabelle. La ligne `Some rule when C.check rule obligation` est la seule qui mène à `Accepted` : il existe un certificat, et le vérificateur l'accepte. À partir d'une obligation juste, une acceptation à tort ne peut donc venir que de `Ee_translate` ou de `C`.

### 11.3 La traduction transmet toutes les hypothèses et tous les symboles

La traduction doit respecter un contrat en trois points, écrit en tête de son interface.

1. Toute hypothèse est transmise, qu'elle soit utilisable ou masquée. Le domaine d'une déclaration `NEW c \in S` compte comme une hypothèse.
2. Un fait n'est transmis comme prouvé que s'il porte la marque « prouvé ».
3. Le sens des formules est conservé.

Le premier point découle de la phrase de la section 9.2. Un fait prouvé vaut pour les comportements qui satisfont *toutes* les hypothèses du contexte. Chacune doit donc être insensible au bégaiement, même masquée. Si la traduction ne sait pas exprimer une hypothèse, elle la transmet comme une formule inconnue, que le vérificateur tient pour sensible au bégaiement : l'élimination est refusée. À l'inverse, un fait prouvé qui n'est pas traduisible est omis, car ne pas utiliser un fait vrai est sans danger.

La traduction remplace aussi chaque nom par sa définition, même si le `BY` ne la cite pas. La formule `High(h, ...)!Spec` devient donc un terme complet, avec ses trois actions. Au-delà de trois millions de nœuds, l'étape est refusée.

Il reste à désigner les variables. Un nom ne suffit pas, car un même nom peut être lié plusieurs fois. La traduction utilise donc des numéros : `TVar 0` est la dernière variable déclarée, `TVar 1` l'avant-dernière, et ainsi de suite. Le numéro d'une variable augmente de 1 sous chaque nouvelle déclaration, comme sur la figure 21.

![Figure 21. Numérotation des variables](fig/fig21-numeros.svg)

*Figure 21. Les numéros des variables dans l'obligation de la ligne 103. `x` en porte quatre. Le passage de 3 à 4, entre le but et l'étape `<1>2`, vient de la déclaration de `h`.*

Cette notation est difficile à lire, mais elle a deux avantages. Deux formules égales au nom près des variables liées ont exactement le même terme. Et deux variables de même nom ne peuvent pas être confondues, alors que plusieurs défauts de l'annexe F sont de telles confusions.

### 11.4 Le vérificateur conclut par comparaison de termes

L'obligation transmise pour la ligne 103 contient trois hypothèses, trois faits prouvés et un but. Son impression occupe environ 150 lignes. Le résumé suivant remplace les longues formules par leur nom.

```text
0  hypothèse masquée   Low!Spec                                 (x = TVar 1, last = TVar 0)
1  hypothèse masquée   TRUE
2  hypothèse masquée   Low!Spec
3  fait prouvé         sous 1 variable, H!History  donne  TEE (TEE High!Spec)     (x = TVar 4)
4  fait prouvé         TEE H!History
5  fait prouvé         TRUE
but                    TEE (TEE High!Spec)                                        (x = TVar 3)
certificat             EEElim
```

`TEE` est la représentation de `\EE`. Les lignes 0 à 2 sont les trois hypothèses de la figure 19, et les lignes 3 à 5 sont `<1>2`, `HistoryExists` et `EEElim`. Les dix faits prouvés et masqués de la même figure ne sont pas transmis.

La formule `H!History` est écrite en entier ci-dessous, telle que le vérificateur la reçoit. Ici `TVar 0` est `h` et `TVar 2` est `x`.

```text
(TAnd
  (TEq (TVar 0) (TOp Enum []))                                    \* h = {}
  (TBox
    (TSquare
      (TAnd
        (TNot (TEq (TPrime (TVar 2)) (TVar 2)))                   \* x' # x
        (TEq (TPrime (TVar 0))                                    \* h' =
             (TOp If [(TNot (TEq (TPrime (TVar 2)) (TOp (Num "0") []))),
                      (TOp (Name "builtin Cup") [(TVar 0), (TOp Enum [(TPrime (TVar 2))])]),
                      (TVar 0)])))                                \*   IF x' # 0 THEN h \cup {x'} ELSE h
      (TOp Tuple [(TVar 0), (TVar 2)]))))                         \* _<<h, x>>
```

Les commentaires `\*` sont ajoutés. `TBox` est `[]`, `TSquare A v` est `[A]_v`, `TPrime` est le prime et `TEq` l'égalité. `TOp` applique un opérateur constant à une liste d'arguments entre crochets : `(TOp (Num "0") [])` est le nombre 0, et `(TOp Enum [])` l'énumération vide, donc `{}`. L'union porte un nom que le vérificateur n'interprète pas.

Sur cette étape, le contrôle se ramène à cinq conditions.

1. Le but est insensible au bégaiement, ainsi que le corps de chaque `\EE` du but et du fait éliminé. Ces formules sont faites de prédicats d'état et de `[][A]_v`.
2. Les trois hypothèses, bien que masquées, le sont aussi. `Low!Spec` a la forme `Init /\ [][Next]_v`.
3. La conclusion du fait 3 est le but, une fois décalés de 1 les numéros des variables du contexte. Le `x` du but, numéro 3, devient le numéro 4 du fait. Cette égalité établit en même temps que `h` ne figure pas dans le but.
4. Un fait utilisable a la forme `\EE h : F`. C'est le fait 4.
5. Chaque prémisse du fait 3 est l'une des conjonctions de `F`. L'unique prémisse est `H!History`, qui est `F` elle-même.

Le vérificateur ne fait donc que comparer et parcourir des arbres. Le contenu mathématique se trouve dans le théorème `HistoryExists` et dans la preuve que ces conditions suffisent. L'annexe B.3 donne la forme générale, où le fait éliminé peut avoir plusieurs variables et d'autres prémisses.

La dernière étape de la preuve, `BY <1>6, EEIntro`, à la ligne 112, demande des témoins. La recherche fournit ce certificat.

```text
EEIntro
  [(TVar 2),
   (TOp If
     [(TAnd (TEq (TVar 4) (TOp (Num "0") [])) (TEq (TVar 0) (TOp (Num "0") []))),
      (TVar 1),
      (TOp (Num "0") [])])]
```

Dans ce contexte, `x`, `last`, `h`, `p` et `s` portent les numéros 4 à 0. Le certificat se lit donc `shown <- h` et `secret <- IF x = 0 /\ s = 0 THEN p ELSE 0`. Ce second terme est la définition de `secretBar(p, s)`, retrouvée dans le fait `<1>6`.

Le vérificateur remplace `shown` et `secret` par ces témoins dans le corps du but. Il obtient quatre conjonctions : les trois égalités de `High!Init` et la formule `[][High!Next]_v`. Il trouve les quatre parmi les faits utilisables, et l'étape est acceptée.

### 11.5 Un refus indique la condition qui manque

Le fichier `RefusBegaiement.tla` contient un énoncé faux et une preuve presque complète.

```tla
THEOREM NoFirstStep == ASSUME x' # x PROVE FALSE
<1>1. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s)
               PROVE  FALSE
  BY StutterExists, EEElim
<1>2. S!AfterInit(x, s) /\ [S!AfterNext(x, s)]_<<s, x>>
  BY <1>1, PTL DEF S!After
<1>. QED BY <1>2 DEF S!AfterInit, S!AfterNext
```

Le théorème affirme que le premier pas ne change jamais `x`. La preuve utilise la variable de bégaiement du chapitre 6 : `S!After` impose au début un pas supplémentaire, pendant lequel `x` ne change pas, ce qui contredit l'hypothèse `x' # x`.

L'erreur est dans la première étape. La variable `s` existe pour un comportement auquel on a ajouté des pas, et `x' # x` n'est plus vraie du premier pas de celui-ci. C'est la condition de la section 3.3, cette fois sur une hypothèse.

Les deux analyseurs donnent le même résultat : sept des huit obligations sont prouvées, et l'élimination est refusée.

```text
The rule EEElim does not apply: the context contains the usable assumption
    x' # x
which is not invariant under stuttering: it is an action-level formula.  (A fact proved in
the current proof, or a theorem, would be accepted; an assumption is not, because it is
known only for the current behavior.)
```

Le message nomme l'hypothèse en cause et la condition non remplie. La parenthèse rappelle le rôle de la marque : un fait prouvé serait vrai aussi du comportement qui a des pas en plus.

Le second refus fréquent concerne le témoin. Dans `RefusTemoin.tla`, le fait donné à `EEIntro` est seulement la partie `[][...]_v` de la spécification.

```text
The rule EEIntro does not apply: no declared variable or other state function was found that
can replace each bound variable so that every conjunct of the body is a usable fact [...];
for instance, with shown <- h, secret <- IF /\ x = 0 /\ s = 0 THEN p ELSE 0 the conjunct
x = 0 is not among them [...]
```

La recherche a trouvé les bons témoins, et le message indique la conjonction qui manque, `x = 0`. L'utilisateur doit donc citer aussi le prédicat initial. Ces messages sont produits par un programme séparé, qui n'intervient pas dans le verdict.

### 11.6 Pour les autres prouveurs, une formule `\EE` est un atome

Il reste à savoir ce que devient une formule `\EE` dans une étape confiée à un autre prouveur. L'étape `<1>3` en donne un exemple.

```tla
<1>3. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
```

LS4 reçoit l'obligation suivante. Nous avons abrégé les noms des atomes et retiré le préfixe `VARIABLE_` des variables.

```text
  ASSUME NEW VARIABLE x_, NEW VARIABLE last_, NEW VARIABLE h_,
         ?U ,
         [](ASSUME NEW VARIABLE last__1 PROVE  ?U => ?E) ,
         TRUE 
  PROVE  ?E
```

L'atome `?U` remplace `Low(last)!Spec`, dont la définition n'a pas été citée. L'atome `?E` remplace la formule `\EE p : P!Prophecy(x, p)` entière. LS4 sait seulement que deux occurrences du même atome ont la même valeur. C'est correct à condition que deux formules de sens différent ne reçoivent jamais le même atome. C'est aussi incomplet : LS4 ne sait pas, par exemple, que `\EE p : A` découle de `A`.

Un point semble contredire cette condition. Le théorème `ProphecyExists` a sa propre variable `last`, notée ici `last__1`, et le contexte en a une autre, `last_`. Pourtant `Low(last)!Spec` reçoit le même atome `?U` dans les deux cas. En effet, le théorème vaut pour *toute* variable. tlapm a le droit de l'appliquer à une variable particulière, et il choisit celle du contexte qui porte le même nom dans le texte source. C'est l'origine de la règle « garder le même nom » du tableau 7 : si la variable du contexte s'appelle autrement, tlapm ne trouve pas l'instance utile, et LS4 échoue.

Le `[]` placé devant le théorème vient de sa marque de temps, puisqu'un théorème vaut toujours. L'hypothèse `?U` n'est connue que dans l'état courant, et n'a pas de `[]`.

**Conséquence pratique.** Pour croire à une étape sur `\EE`, il faut croire, en plus de ce que demande toute étape (section 10.5), à la traduction et aux marques. La recherche et les messages peuvent être faux sans danger.

## 12. tlapm prouvait des théorèmes faux sans `\EE` ; les défauts trouvés sont corrigés ou refusés

Les règles de `\EE` reposent sur les obligations que tlapm construit. Nous avons donc cherché des erreurs dans cette construction, et nous en avons trouvé dans l'amont, sans lien avec `\EE`. Ce chapitre présente trois défauts de causes différentes, la correction d'ensemble, le bilan, puis deux défauts trouvés plus tard. L'annexe F donne la liste complète.

Pour chacun des trois défauts, et pour un quatrième présenté en 12.4, un petit fichier de `code/partie3/trous/` prouvait un théorème faux. Nous avons exécuté ces quatre fichiers avec les deux versions de tlapm et les deux analyseurs. L'amont prouve le théorème faux dans les huit cas, et la version décrite dans aucun.

### 12.1 `ENABLEDrules` prouvait `FALSE` à partir d'une hypothèse sur l'état suivant

Le pragma `ENABLEDrules` applique une règle connue : de `A => B`, on déduit `ENABLED A => ENABLED B`. Voici l'essentiel du fichier `TrouEnabledRules.tla`, avec ses commentaires traduits.

```tla
LEMMA L == ASSUME NEW c \in {x'} PROVE ENABLED (x' # c) => ENABLED FALSE
<1>1. (x' # c) => FALSE  OBVIOUS              \* vrai : ici c est x'
<1>. QED BY <1>1, ENABLEDrules                \* faux : c est fixe, x' ne l'est pas

LEMMA E == ASSUME NEW c PROVE ENABLED (x' # c) /\ ~ENABLED FALSE
...
THEOREM FALSE
<1>1. \A c \in {x'} : FALSE  BY L, E
<1>. QED BY <1>1
```

L'amont prouve les quinze obligations. Le lemme `E` est vrai, car on peut toujours atteindre un état où `x` diffère de `c`. Le lemme `L` est donc faux, et l'erreur est dans son `QED`. La figure 22 en montre la cause.

![Figure 22. La prémisse connue pour un seul état suivant](fig/fig22-enabledrules.svg)

*Figure 22. À gauche, la situation dans laquelle `<1>1` est établie. À droite, les états que considère `ENABLED`. Exemple avec `c = 1`. Vert : prémisse vraie ; rouge : prémisse fausse.*

La constante `c` est la valeur de `x` dans l'état suivant réel, et `(x' # c) => FALSE` est vraie pour cet état-là. Or `ENABLED A` parle d'un état suivant quelconque. La prémisse doit donc valoir pour tous les états suivants possibles, ce que l'hypothèse `c \in {x'}` ne permet pas d'affirmer.

La correction exige que toutes les hypothèses du contexte, utilisables ou masquées, soient des constantes ou des prédicats d'état, donc sans prime ni opérateur temporel. Le domaine d'un `NEW c \in S` compte comme une hypothèse. Cette condition tient en une fonction de quinze lignes. Elle a remplacé 641 lignes, qui parcouraient la structure de la preuve à la recherche des cas interdits et laissaient passer plusieurs formes du défaut. Le théorème Isabelle `ENABLEDrules` établit qu'elle suffit, et `ENABLEDrules_needs_condition` qu'elle ne peut pas être supprimée.

La condition a un coût : une étape placée sous une hypothèse d'action, même inutile, est maintenant refusée. Aucun exemple du dépôt n'est touché.

### 12.2 `INSTANCE` acceptait un opérateur qui dépend de l'état suivant

Le deuxième défaut concerne les modules sans variable. TLA+ autorise à remplacer leurs constantes par des variables, puisque leurs théorèmes ne parlent pas du temps. Voici le fichier `TrouInstance.tla`, avec ses numéros de ligne ; la ligne 2 est un commentaire.

```text
 1  ----------------------------- MODULE TrouInstance -----------------------------
 3  EXTENDS TLAPS, Integers
 4  ---- MODULE Congruence ----
 5  CONSTANTS a, b, F(_)
 6  THEOREM L == a = b => F(a) = F(b)
 7  OBVIOUS
 8  ====
 9  ---- MODULE Two ----
10  EXTENDS TLAPS, Integers
11  VARIABLES x, y
12  F(u) == LET t == u IN ENABLED (x' = 0 /\ t' = 1)
13  J == INSTANCE Congruence WITH a <- x, b <- y, F <- F
14  THEOREM T == x # y
15  <1>1. x = y => F(x) = F(y)   BY J!L
16  <1>2. ~F(x) /\ F(y)          BY ExpandENABLED DEF F
17  <1>. QED BY <1>1, <1>2
18  ====
19  VARIABLE z
20  N == INSTANCE Two WITH x <- z, y <- z
21  THEOREM FALSE
22  BY N!T
23  ================================================================================
```

Le théorème `L` est vrai de tout opérateur `F` dont la valeur ne dépend que de la valeur de son argument. L'opérateur `F` du module `Two` ne satisfait pas cette condition. `F(x)` est fausse, car elle demande que `x'` vaille à la fois 0 et 1. `F(y)` est vraie, car elle demande `x' = 0` et `y' = 1`. Les deux valeurs diffèrent même quand `x = y`.

Lamport nomme *leibniziens* les opérateurs qui conviennent, et la définition de TLA+ réserve l'instanciation à ceux-là. L'amont effectue ce contrôle, et refuse le fichier si l'on écrit directement `u' = 1`. Mais, comme SANY, il ne reconnaît plus le prime lorsqu'un `LET` sépare `u` de `t'`. Le fichier est donc accepté avec les deux analyseurs, et les dix obligations sont prouvées. `T` affirme alors que deux variables quelconques diffèrent, et la ligne 20, qui remplace l'une et l'autre par `z`, en tire `z # z`.

La version décrite refuse l'instance avant toute preuve.

```text
File "./TrouInstance.tla", line 13, character 52 :
Error in instantiating module 'Congruence': A non-Leibniz operator substituted for 'F'.
```

La correction est un calcul unique, qui énumère toutes les constructions du langage. Pour une construction que le calcul ne connaît pas, la réponse est « non leibnizien ».

**Un opérateur passé en argument demande une condition.** Une définition de TLA+ peut recevoir un opérateur comme paramètre. Elle n'est alors ni leibnizienne ni non leibnizienne par elle-même : la réponse dépend de l'opérateur reçu.

```tla
Ap(op(_), a) == op(a)
Double(a)    == Ap(LAMBDA u : u + u, a)
Peut(a)      == Ap(LAMBDA u : ENABLED (x' = x /\ u' = 0), a)
```

`Double` est leibnizien. `Peut` ne l'est pas : `Peut(x)` est fausse quand `x` vaut 1, car `x'` devrait valoir à la fois 1 et 0, alors que `Peut(y)` est vraie pour toute autre variable `y`, même si `y` vaut aussi 1.

Dans la version décrite, tlapm calcule pour chaque définition une condition, au lieu d'une réponse unique. Pour `Ap`, elle se lit « leibnizien en `a` si `op` l'est ». À chaque emploi, tlapm examine l'opérateur passé et conclut. Il accepte donc `Double` et refuse `Peut`, avec les deux analyseurs (`code/confiance/leibniz/`). Un paramètre déclaré par `CONSTANT Op(_)` est tenu pour leibnizien, comme le demande TLA+. S'il est déclaré avec un niveau plus élevé, comme dans `NEW STATE Op(_)`, la réponse est non.

La première version complète (`2cd28190`) répondait non dès qu'un opérateur était passé. Elle refusait ainsi une étape juste d'une preuve publiée (section 18.5). La condition est appuyée par dix-huit théorèmes faux de la suite de tests, tous refusés, et par des théorèmes vrais, tous prouvés. Elle n'a pas de preuve formelle.

**La même condition décide si un prime peut passer sur l'argument.** Pour comparer deux formules, tlapm remplace parfois `(F(x))'`, la valeur de `F(x)` dans l'état suivant, par `F(x')`, où `F` est appliqué à la valeur suivante de `x`. Trois définitions montrent quand ce remplacement est juste.

- `F(a) == a + 1` : les deux valent `x' + 1`. Le remplacement est juste.
- `F(a) == a + y`, où `y` est une variable : la première vaut `x' + y'`, la seconde `x' + y`. Le remplacement est faux.
- `F(a) == ENABLED (a' # a)` : `F(x')` contiendrait `(x')'`, que TLA+ interdit. Si la définition de `F` est masquée, rien ne signale l'erreur, et le remplacement est à exclure.

Il suffit que la définition de `F` ne contienne aucune variable, ce qui exclut le deuxième cas, et que `F` soit leibnizien, ce qui exclut le troisième. Si l'étape cite `F` par `DEF`, les prouveurs voient sa définition. Sinon, tlapm contrôle ces conditions. S'il ne peut pas conclure, il transmet deux symboles sans rapport, et l'étape peut échouer.

L'amont tient pour leibnizien tout opérateur passé en argument, sans l'examiner. Il prouve ainsi `ASSUME x' = y' PROVE Peut(x)' = Peut(y)'`, que la version décrite refuse (`leibniz_operator_parameter_prime_enabled_stest.tla`). L'énoncé est faux : si `x` et `y` valent 1 dans l'état suivant, `Peut(x)'` est fausse et `Peut(y)'` est vraie. Un tel cas est rare : 22 autres théorèmes faux, écrits pour les opérateurs passés en argument, sont refusés par l'amont comme par `2cd28190`.

### 12.3 Un théorème cité dans sa propre preuve était tenu pour toujours vrai

Le troisième défaut vient de la marque de temps de la section 10.3. Le théorème suivant, du fichier `TrouTemps.tla`, est faux pour le comportement où `y` vaut 1, 0, 1, 0, et ainsi de suite : `A` y est fausse dans l'état 0 et vraie dans l'état 1.

```tla
A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ~A
  <2>1. SUFFICES ASSUME A PROVE FALSE  OBVIOUS
  <2>. QED BY <2>1, T, PTL DEF A
<1>. QED BY <1>1, PTL
```

L'étape `<2>` cite `T` à l'intérieur de sa propre preuve. Cette citation n'est pas en soi une erreur : tlapm demande alors de prouver `T` à cet endroit. C'est facile, puisque l'hypothèse `A` implique `A \/ []~A`.

L'erreur est dans la durée de validité de ce fait. Déduit d'une hypothèse sur l'état courant, il ne vaut que dans cet état. L'amont lui donnait la marque « toujours », comme à un théorème prouvé. Voici ce que LS4 recevait, où `Y` abrège l'atome qui remplace `y = 0`.

```text
amont            ASSUME  Y /\ []<>Y /\ []<>~Y ,   [](A \/ []~A)    PROVE  FALSE
version décrite  ASSUME  Y /\ []<>Y /\ []<>~Y ,      A \/ []~A     PROVE  FALSE
```

Le seul écart est le `[]` placé devant `(A \/ []~A)`. Il rend les hypothèses contradictoires, et LS4 répondait donc que `FALSE` en découle. Les huit obligations étaient prouvées.

Depuis la correction, un théorème cité avant la fin de sa preuve n'est plus tenu pour toujours vrai. Sous une hypothèse sur l'état courant, comme ici, il ne vaut que dans cet état.

### 12.4 Les corrections rendent explicite ce qui était supposé

Ces trois défauts ont un point commun : une fonction supposait une propriété du contexte ou d'un opérateur, sans que rien ne l'établisse. Corriger un cas laissait donc passer le suivant.

Nous avons donc remplacé plusieurs contrôles dispersés par des informations calculées en un seul endroit. La plus importante est la marque « prouvé » de la section 10.3. L'absence de marque signifie « hypothèse », ce qui est le choix prudent : une marque oubliée fait refuser une étape, et seule une marque ajoutée à tort serait dangereuse.

Deux dispositions limitent ce risque. Une seule fonction du programme crée la marque. Et le compilateur OCaml rejette tout code qui présenterait un fait au vérificateur comme prouvé sans avoir consulté la marque. Un risque demeure : une fonction qui recopie les propriétés d'un nœud de l'arbre recopie aussi sa marque. Le chapitre 16 décrit la preuve que les marques sont posées au bon endroit, dans un modèle. Ce modèle ne couvre pas la citation d'un théorème d'une instance avec paramètres, ajoutée par les dernières corrections (section 10.6.3).

Le pragma `ENABLEDrewrites` avait un quatrième défaut du même ordre (`TrouRewrites.tla`). Il remplaçait `ENABLED c` par `c` quand `c` n'a pas de prime. Or `ENABLED c` est toujours un booléen, alors que `c` peut valoir 3. On prouvait ainsi que toute valeur est un booléen, puis `FALSE`. La correction écrit `c /\ TRUE`, sauf si la forme de `c` garantit un booléen.

### 12.5 L'amont prouve un tiers des théorèmes faux de la suite de tests

Presque chaque défaut a donné au moins un *test de théorème faux*, c'est-à-dire un fichier qui contient un énoncé faux, que tlapm doit refuser. La version décrite en contient 554. Nous les avons exécutés avec l'amont et l'analyseur par défaut, avec un délai de 60 secondes par fichier. Le tableau 15 donne le résultat.

| Résultat de l'amont, analyseur par défaut | Fichiers |
|---|---|
| le théorème faux est entièrement prouvé | 182 |
| une obligation au moins n'est pas prouvée | 217 |
| tlapm s'arrête sur une erreur ; 103 de ces fichiers citent une règle de `\EE` ou un module `Aux*`, que l'amont ne contient pas | 155 |
| Total | 554 |

*Tableau 15. Les tests de la version décrite, exécutés avec l'amont. Source : `code/controler/amont_554.txt`, et une exécution séparée pour le fichier placé dans un sous-dossier.*

Le résultat ne dépend pas beaucoup de l'analyseur. L'amont, exécuté avec SANY sur les 182 fichiers de la première ligne, en prouve encore 127. Il s'arrête sur 38 autres, dont 27 que SANY rejette, et refuse les 17 derniers. Des fichiers que l'amont refuse avec son analyseur, nous n'avons exécuté avec SANY que les plus récents : il en prouve deux. Le nombre 182 est donc un minimum.

La version décrite ne prouve aucun des 554 théorèmes, ni avec son analyseur ni avec SANY. Un refus signifie qu'aucune preuve n'a été trouvée, et non que l'énoncé a été reconnu comme faux (section 18.1).

Ce résultat ne remet pas en cause les preuves existantes. Nous avons cherché des théorèmes faux de manière systématique, et nous n'avons pas rencontré de preuve publiée qui dépende de l'un de ces défauts. Parmi les 37 fichiers avec preuves du dossier `examples/` de l'amont, 34 étaient entièrement prouvés par l'amont et par la première version complète, et les trois autres donnaient le même résultat avec les deux (annexe E.8). La section 18.5 donne le résultat pour les 75 modules avec preuves de la collection `tlaplus/Examples`.

Ces défauts importent même à qui n'utilise pas `\EE`. Une preuve par raffinement utilise `INSTANCE`, une preuve de vivacité `ENABLED` et `PTL`. Certaines situations fautives sont ordinaires : une simple erreur de nom suffit pour citer un théorème dans sa propre preuve. Les corrections sont donc utiles sans les règles de `\EE`, et elles peuvent être proposées à l'amont d'abord, séparément.

### 12.6 D'autres défauts de cette famille ont été trouvés après ces corrections

La première version complète corrigeait les défauts des sections 12.1 à 12.4. Des recherches systématiques y ont pourtant trouvé d'autres théorèmes faux acceptés ; le chapitre 18 les présente. En voici deux. L'amont et cette version les prouvaient avec les deux analyseurs, et la version décrite les refuse.

**Deux variables confondues dans la recherche d'un fait.** Le fichier `OuvertCapture.tla` prouvait `FALSE`.

```tla
THEOREM FALSE
<1>1. \A u : u = u                       OBVIOUS
<1>2. ASSUME NEW c PROVE \A u : u = c    BY (\A u : u = c)
<1>3. 1 = 0                              BY <1>2
<1>. QED BY <1>3
```

L'étape `<1>2` cite comme fait la formule qu'elle doit prouver, ce qui engendre une obligation pour ce fait. Avant d'appeler un prouveur, tlapm cherche si la formule figure déjà dans le contexte. Les variables y sont numérotées, comme à la figure 21. Une erreur de décalage faisait confondre la constante `c` avec la variable liée `u`. La formule `\A u : u = c` était donc prise pour `\A u : u = u`, et déclarée triviale. La version décrite refuse cette obligation, une des sept du fichier.

**Une définition invisible prise pour une autre.** L'exemple `OuvertLocal` réunit deux modules étendus qui définissent le même nom.

```text
---- MODULE Premier ----        ---- MODULE Second ----        EXTENDS Premier, Second
Inv == TRUE                     LOCAL Inv == FALSE             THEOREM ~Inv
====                            ====                           BY DEF Inv
```

Le théorème, à droite, est faux, puisque `Inv` y désigne la définition du premier module. La définition locale du second, qui devrait être invisible, prenait sa place. Le traitement des noms de la section 10.6 corrige ce défaut.

Ce second défaut atteignait aussi `\EE` dans la première version complète. Si un module étendu contenait une définition `LOCAL Trace(v, c, t) == FALSE`, elle remplaçait la définition `Trace` d'`AuxKernel` dans les théorèmes de la bibliothèque. Le théorème `StepsExist` devenait un énoncé faux, marqué « prouvé », et `EEElim` en déduisait `FALSE` (`OuvertTrace`). Le vérificateur répondait correctement à la question posée, mais cette question contenait un fait faux, comme l'annonçait la section 10.5.

Il faut donc séparer deux affirmations. Les règles de `\EE` sont prouvées, et nous n'y connaissons pas de défaut. Le reste de tlapm a été amélioré, sans que le nombre des défauts restants soit connu. Chaque recherche faite jusqu'ici a trouvé un défaut, et les dernières corrections sont sans recherche depuis (section 18.3) : il faut donc supposer qu'il en reste.

**Conséquence pratique.** Ne pas citer un théorème dans sa propre preuve. Avec l'amont, donner aussi des noms distincts aux définitions et aux hypothèses des modules étendus ensemble. La section 18.5 réunit les précautions utiles avec la version décrite, dont l'emploi des deux analyseurs.

**Domaine de validité.** Les corrections de ce chapitre sont testées et relues. Seules la condition d'`ENABLEDrules`, les réécritures d'`ENABLEDrewrites`, la règle de calcul des temps et la pose des marques ont en plus un modèle prouvé dans Isabelle. Pour `INSTANCE`, l'analyse et les traductions vers les prouveurs, les corrections n'ont pas d'autre appui que les tests et la lecture.
