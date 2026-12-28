# Partie I. `\EE` et les variables auxiliaires, par l'exemple

Cette partie présente les notions dont dépend tout le reste : le sens de `\EE`, les raisonnements qu'il permet et les trois sortes de variables auxiliaires. Un seul système sert d'exemple jusqu'à la section 7.5, le quiz du dossier `examples/temporal_quantifiers/6_combined`. Les chapitres 4, 5 et 6 isolent chacun une variable auxiliaire, et le chapitre 7 les réunit. La section 7.6 applique la méthode à un exemple publié.

Les modules écrits pour ce rapport sont dans le dossier `code/`. Ceux que le texte attribue aux exemples sont dans `examples/temporal_quantifiers/`. Les modules `Aux...` forment la bibliothèque ; ils sont dans `library/`, où tlapm les trouve sans option. Chaque module prouvé l'est avec les deux analyseurs syntaxiques de tlapm : l'analyseur par défaut, et SANY, qui se choisit par l'option `--parser sany`. L'annexe G.13 précise les exceptions de la section 7.6. Le tableau 8 donne le nombre d'obligations de chaque module.

Une preuve qui contient `\EE` dépend, en plus des prouveurs habituels, de quelques règles nouvelles. La partie II les énonce et les justifie. La partie I montre comment on s'en sert.

## 1. Le quiz : l'énoncé du raffinement cache des variables des deux côtés

Ce chapitre présente les deux spécifications du quiz, puis la forme de l'énoncé qui les relie. Cette forme est celle de tous les raffinements entre spécifications qui ont des variables internes.

### 1.1 Deux descriptions du même tableau

Un quiz affiche des nombres sur un tableau. Le tableau est vide, puis il montre un nombre, puis il est effacé, et ainsi de suite. La variable `x` décrit le tableau et vaut 0 quand il est vide. C'est la seule chose que les joueurs voient.

Le module `QuizLow` décrit le quiz tel qu'il est réalisé. Le nombre est choisi au moment de l'affichage. Il est plus grand que tous les précédents, donc nouveau, et il suffit de garder le dernier nombre affiché, dans `last`.

```tla
Init  == x = 0 /\ last = 0
Show  == x = 0 /\ x' \in Nat /\ x' > last /\ last' = x'
Clear == x # 0 /\ x' = 0 /\ last' = last
Next  == Show \/ Clear
Spec  == Init /\ [][Next]_<<x, last>>
```

Le module `QuizHigh` décrit le quiz tel que les joueurs le comprennent. L'animateur choisit d'abord un nombre secret, dans un pas interne `Choose`, puis il l'affiche. Un nombre n'est jamais affiché deux fois.

```tla
Init   == x = 0 /\ shown = {} /\ secret = 0
Choose == /\ x = 0 /\ secret = 0 /\ secret' \in Nat \ {0}
          /\ UNCHANGED <<x, shown>>
Show   == /\ x = 0 /\ secret # 0 /\ secret \notin shown
          /\ x' = secret /\ shown' = shown \cup {secret} /\ secret' = 0
Clear  == x # 0 /\ x' = 0 /\ UNCHANGED <<shown, secret>>
Next   == Choose \/ Show \/ Clear
Spec   == Init /\ [][Next]_<<x, shown, secret>>
```

Nous appellerons *réalisation* le premier module et *spécification* le second. La variable `x` est dite *visible*. La variable `last` est *interne* à la réalisation ; `shown` et `secret` sont internes à la spécification. Le mot *pas* désignera toujours une transition entre deux états, et le mot *étape* une étape de preuve.

La figure 1 présente un comportement de chaque module. Chaque colonne est un état et chaque ligne une variable. Les figures 1 à 17 emploient les mêmes couleurs.

![Figure 1. Deux comportements qui montrent les mêmes nombres](fig/fig1-deux-quiz.svg)

*Figure 1. En haut, la réalisation ; en bas, la spécification. Les colonnes vides du haut alignent les deux dessins : la réalisation n'a pas d'état à cet endroit.*

Les deux comportements montrent 1, puis 5. Ils diffèrent par leurs variables internes et par leur longueur, car la spécification fait deux pas `Choose` de plus, qui ne changent pas `x`.

### 1.2 `\EE` retire de l'énoncé les variables internes

Nous voulons énoncer que tout ce que montre la réalisation est permis par la spécification. Posons, dans un module où seule `x` est déclarée :

```tla
Low(last)           == INSTANCE QuizLow
High(shown, secret) == INSTANCE QuizHigh
```

La formule `Low(last)!Spec => High(shown, secret)!Spec` n'est pas l'énoncé cherché. Les variables `shown` et `secret` y sont libres. La formule affirmerait donc que la spécification est satisfaite pour toutes les valeurs de `shown` et de `secret`, même sans rapport avec le quiz, ce qui est faux.

L'énoncé cherché dit qu'il *existe* des valeurs de `shown` et de `secret` qui expliquent ce que l'on voit. Le quantificateur temporel `\EE` exprime cette existence :

```tla
THEOREM Implements ==
  (\EE last : Low(last)!Spec) => \EE shown, secret : High(shown, secret)!Spec
```

Le `\EE` de droite transforme la spécification interne en une propriété de `x` seule. Celui de gauche fait de même pour la réalisation. Prouver `Low(last)!Spec => \EE shown, secret : ...` pour une variable `last` quelconque reviendrait au même, puisque `last` n'apparaît pas à droite. La forme avec deux `\EE` a l'avantage de ne parler que de `x` ; elle coûte une seule étape de preuve (section 3.2).

### 1.3 Le *refinement mapping* échoue pour trois raisons

Prouver ce théorème, c'est fournir les valeurs de `shown` et de `secret` le long de chaque comportement de `QuizLow`. La méthode habituelle, le *refinement mapping*, les calcule à partir de l'état courant de la réalisation, donc à partir de `x` et de `last`. Elle échoue ici pour trois raisons.

1. **Le passé.** `shown` contient tous les nombres affichés, et la réalisation n'en garde qu'un.
2. **Le futur.** `secret` est le nombre qui sera affiché ensuite, et la réalisation ne l'a pas encore choisi.
3. **Un pas manquant.** La réalisation n'a aucun pas qui corresponde à `Choose`.

Chacune de ces raisons a son remède, une *variable auxiliaire* : une variable que l'on ajoute à la réalisation pour les besoins de la preuve. Pour étudier ces remèdes séparément, nous gardons la réalisation et nous changeons la spécification. Le tableau 1 présente les quatre spécifications intermédiaires, puis `QuizHigh`.

| Module | Variable cachée | Remède | Ce que voient les joueurs, comparé à `QuizHigh` | Chapitre |
|---|---|---|---|---|
| `QuizSeuil` | `seuil`, le plus petit nombre permis | aucun : `last + 1` | moins de comportements : les nombres augmentent | 3 |
| `QuizMemoire` | `shown`, les nombres affichés | historique | les mêmes : aucun nombre deux fois | 4 |
| `QuizAnnonce` | `secret`, choisi dès l'effacement | prophétie | plus : tout nombre non nul | 5 |
| `QuizPret` | `pret`, un booléen mis à `TRUE` par un pas interne | bégaiement | plus : tout nombre non nul | 6 |
| `QuizHigh` | `shown` et `secret` | les trois | | 7 |

*Tableau 1. Une réalisation, cinq spécifications.*

`QuizMemoire` et `QuizHigh` permettent exactement les mêmes affichages, et pourtant la première demande une variable auxiliaire et la seconde trois. La difficulté d'une preuve de raffinement dépend donc de la forme interne de la spécification, et pas seulement de ce qu'elle permet.

**Conséquence pratique.** Un énoncé de raffinement entre deux spécifications qui ont des variables internes a la forme `(\EE m : Low(m)!Spec) => \EE y : High(y)!Spec`. Toute la difficulté de la preuve est de donner les valeurs de `y`.

## 2. `\EE x : F` donne à `x` une valeur dans chaque état, et permet de répéter des états

Ce chapitre donne le sens de `\EE`, dont dépendent toutes les règles de la suite. Une première définition suffit pour l'intuition, mais elle est fausse. La seconde est celle de Lamport. Viennent ensuite `\AA`, puis huit formules courtes qui permettent au lecteur de contrôler sa compréhension.

### 2.1 Une valeur par état, et non une valeur pour tout le comportement

Rappelons qu'un comportement est une suite infinie d'états, et qu'un état donne une valeur à chaque variable. Il y a donc deux façons d'affirmer qu'une valeur existe.

- `\E c : F` : il existe *une* valeur `c`, la même dans tous les états, telle que `F` est vraie. Le nom `c` désigne une constante.
- `\EE v : F` : il existe *une suite de valeurs*, une par état, telle que `F` est vraie quand `v` prend ces valeurs. Le nom `v` désigne une variable, et `v'` a un sens dans `F`.

La figure 2 oppose les deux sur un même comportement de `y`. À gauche, un nombre `c` majore toutes les valeurs de `y`. À droite, une variable `v` vaut le double de `y` dans chaque état.

![Figure 2. Une valeur pour tout le comportement, ou une valeur par état](fig/fig2-valeur-par-etat.svg)

*Figure 2. À gauche, une constante ; à droite, une variable.*

La case `c` s'étend sur toutes les colonnes, alors que la ligne `v` se remplit case par case. `\EE` consiste donc à *ajouter une ligne* au dessin.

### 2.2 La définition naïve échoue sur le pas `Choose`

La lecture précédente suggère une définition :

> *Définition naïve.* Un comportement σ satisfait `\EE x : F` si l'on peut changer les valeurs de `x` dans les états de σ de façon à obtenir un comportement qui satisfait `F`.

Appliquons-la à `\EE shown, secret : High(shown, secret)!Spec` et au comportement où `x` vaut 0, puis 1, puis 0. La figure 3 présente ce que l'on doit écrire dans la ligne `secret`. La ligne `shown` ne pose pas de difficulté et n'est pas dessinée.

![Figure 3. La définition naïve ne laisse pas de place au pas Choose](fig/fig3-definition-naive.svg)

*Figure 3. Deux exigences incompatibles pour une seule case.*

La formule `Init` exige `secret = 0` dans l'état 0. Or le pas suivant affiche 1 : c'est un pas `Show`, qui exige `secret = 1` dans ce même état. Aucune valeur ne convient. Avec la définition naïve, ce comportement ne satisfait donc pas la spécification, alors que rien, pour les joueurs, ne le distingue d'un quiz correct.

Le défaut est plus général. Si l'on répète l'état 0, `x` vaut 0, 0, 1, 0, et la ligne `secret` se remplit : 0, 1, 0, 0. La définition naïve distingue donc deux comportements qui ne diffèrent que par une répétition. Or une formule de TLA doit être *insensible au bégaiement* : sa valeur ne change pas quand on répète des états ou quand on enlève des répétitions. Lamport donne cet argument avec un exemple semblable [TLA, p. 32-33].

### 2.3 La définition exacte autorise la répétition d'états

Le remède consiste à permettre l'ajout de répétitions avant d'écrire la ligne cachée. C'est l'équation (49) de *The Temporal Logic of Actions* [TLA, p. 33] :

> σ satisfait `\EE x : F` si et seulement s'il existe deux comportements ρ et τ tels que
> 1. ♮σ = ♮ρ ;
> 2. ρ =ₓ τ ;
> 3. τ satisfait `F`.

Lisons ces trois lignes symbole par symbole.

- ♮σ est le comportement σ privé de ses répétitions. Si σ finit par ne plus changer, la répétition finale est gardée, car un comportement est infini. L'égalité ♮σ = ♮ρ signifie donc que l'on passe de σ à ρ en ajoutant et en enlevant des répétitions. Nous dirons que σ et ρ sont *égaux au bégaiement près*.
- ρ =ₓ τ signifie que ρ et τ ont les mêmes valeurs dans chaque état, sauf peut-être pour `x`.
- τ est le comportement complet, avec la ligne cachée remplie. C'est de lui que l'on demande `F`.

La figure 4 applique la définition à l'exemple qui avait échoué.

![Figure 4. Les trois comportements de l'équation (49)](fig/fig4-equation-49.svg)

*Figure 4. De σ à ρ, on répète un état ; de ρ à τ, on remplit la ligne cachée. La valeur 7 est arbitraire.*

L'état encadré en tireté est une copie du précédent. Il donne au pas `Choose` la place qui lui manquait. Les valeurs de `secret` dans σ n'ont aucune importance, puisqu'on les remplace : c'est en ce sens que `secret` est cachée.

Dans tous nos dessins, on passe de σ à ρ en ajoutant des répétitions. La définition permet aussi d'en enlever, ce qui rend la relation symétrique. Pour un corps `F` insensible au bégaiement, cette liberté n'apporte rien : si un τ convient, un τ obtenu par ajouts seuls convient aussi (annexe G.3).

> **À propos du livre *Specifying Systems*.** La définition imprimée à la page 316 est différente, et ne convient pas (annexe G.3). Nous n'utilisons que l'équation (49).

### 2.4 `\AA` est la négation de l'existence d'un contre-exemple

Le quantificateur `\AA` est défini à partir de `\EE` :

    \AA x : F   ==   ~ \EE x : ~F

Un comportement satisfait `\AA x : F` si la formule `F` est vraie quelles que soient les répétitions que l'on ajoute et les valeurs que l'on donne à `x`. Nous l'emploierons surtout sous la forme `\AA v : \EE h : H(v, h)`, qui se lit : « quel que soit le comportement de `v`, on peut lui ajouter une variable `h` telle que `H(v, h)` ». Tous les théorèmes sur les variables auxiliaires ont cette forme.

### 2.5 Huit formules pour contrôler sa compréhension

La variable `y` est libre dans les huit formules suivantes. Une formule est dite *vraie* si tout comportement la satisfait, et *fausse* s'il existe un comportement qui ne la satisfait pas. Le lecteur est invité à décider avant de lire les réponses.

1. `\E c : [](y = c)`
2. `\EE x : [](y = x)`
3. `\EE x : [](x \in Nat /\ x < y)`
4. `\EE x : x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x, y>>`
5. `\EE x : [][y' = x]_y`
6. `(\EE x : [](x = 0)) /\ (\EE x : [](x = 1)) => \EE x : [](x = 0) /\ [](x = 1)`
7. `\AA x : \EE z : [](z # x)`
8. `\EE z : \AA x : [](z # x)`

Les réponses sont établies par le module `VraiFaux`. tlapm y prouve les formules vraies. Pour les autres, il prouve que la formule est fausse sur le comportement indiqué.

1. **Fausse.** Une seule valeur `c` devrait égaler toutes les valeurs de `y`. Le comportement où `y` vaut 0 puis 1 réfute la formule.
2. **Vraie.** On recopie la ligne `y` dans la ligne `x`. La comparaison avec la formule 1 résume la différence entre `\E` et `\EE`.
3. **Fausse.** Si `y` vaut toujours 0, aucun naturel n'est plus petit. `\EE` affirme qu'une suite de valeurs existe ; il ne rend pas satisfiable une contrainte qui ne l'est pas.
4. **Vraie.** La formule demande que `x` passe de 0 à 1 avant tout changement de `y`. Il suffit de répéter l'état 0 et de changer `x` pendant ce pas. Avec la définition naïve, un comportement où `y` change dès le premier pas la réfuterait. L'obstacle est le même que pour `Choose`.
5. **Vraie.** Il faut que `x` contienne d'avance la prochaine valeur de `y`. On la lit plus loin dans le comportement, qui est donné en entier. Si `y` ne change plus, `x` peut valoir n'importe quoi. C'est une prophétie (chapitre 5) ; la section 8.2 montre le fait général dont tlapm la déduit.
6. **Fausse**, dans tout comportement. Rien n'oblige les deux `x` de gauche à être la même variable. Comme `\E`, `\EE` ne se distribue pas sur `/\`.
7. **Vraie.** Pour chaque ligne `x`, on calcule une ligne `z` qui en diffère dans chaque état, par exemple `IF x = 0 THEN 1 ELSE 0`.
8. **Fausse**, dans tout comportement. Une fois `z` choisie, il suffit de prendre `x` égale à `z`. L'ordre des quantificateurs compte, comme pour `\A` et `\E`.

**Conséquence pratique.** Pour lire `\EE x : F`, on imagine une ligne de plus dans le tableau du comportement, avec le droit de dédoubler des colonnes. Pour réfuter `\EE x : F`, on cherche un comportement des autres variables où aucune ligne ne convient.

## 3. On raisonne avec `\EE` comme avec `\E`, sous deux conditions

Ce chapitre présente les deux règles dont toutes les preuves de la suite sont faites : l'introduction, qui prouve une formule `\EE`, et l'élimination, qui en utilise une. Le raisonnement est celui de `\E`. Deux conditions n'ont pas d'équivalent pour `\E` ; un contre-exemple montre l'origine de chacune. Le chapitre se termine par un tableau de ce que tlapm accepte, puis par la limite qui rend les variables auxiliaires nécessaires.

### 3.1 L'introduction demande un témoin, comme un *refinement mapping*

Pour prouver `\E c : P(c)`, on donne une valeur `e` et on prouve `P(e)`. La règle pour `\EE` est la même : pour prouver `\EE x : F(x)`, on donne une expression `t` et on prouve `F(t)`. L'expression `t` est appelée *témoin*. Elle doit être une *fonction d'état*, c'est-à-dire une expression sans prime, dont la valeur se calcule dans chaque état.

La première spécification intermédiaire, `QuizSeuil`, en donne un exemple. Sa variable cachée `seuil` est le plus petit nombre encore permis :

```tla
Init  == x = 0 /\ seuil = 1
Show  == x = 0 /\ x' \in Nat /\ x' >= seuil /\ seuil' = x' + 1
Clear == x # 0 /\ x' = 0 /\ seuil' = seuil
Next  == Show \/ Clear
Spec  == Init /\ [][Next]_<<x, seuil>>
```

Le témoin est `last + 1`. La figure 5 présente la ligne qu'il remplit.

![Figure 5. Le témoin donne la ligne cachée, colonne par colonne](fig/fig5-introduction.svg)

*Figure 5. Le témoin `last + 1` remplit la ligne `seuil`.*

Voici le module de preuve complet. Les suivants ont le même en-tête et la même forme, et nous n'en donnerons que des extraits.

```tla
----------------------------- MODULE SeuilRefine -----------------------------
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)    == INSTANCE QuizLow
Seuil(seuil) == INSTANCE QuizSeuil

LEMMA Refinement ==
  ASSUME NEW VARIABLE last
  PROVE  Low(last)!Spec => Seuil(last + 1)!Spec
<1>. DEFINE Inv == x \in Nat /\ last \in Nat
<1>1. Low(last)!Init => Inv /\ Seuil(last + 1)!Init
  BY DEF Low!Init, Seuil!Init
<1>2. Inv /\ [Low(last)!Next]_<<x, last>> => Inv'
  BY DEF Low!Next, Low!Show, Low!Clear
<1>3. Inv /\ [Low(last)!Next]_<<x, last>> => [Seuil(last + 1)!Next]_<<x, last + 1>>
  BY DEF Low!Next, Low!Show, Low!Clear, Seuil!Next, Seuil!Show, Seuil!Clear
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Seuil!Spec

THEOREM Implements == (\EE last : Low(last)!Spec) => \EE seuil : Seuil(seuil)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE seuil : Seuil(seuil)!Spec
  BY EEElim
<1>2. Seuil(last + 1)!Spec  BY <1>1, Refinement, PTL
<1>. QED BY <1>2, EEIntro
==============================================================================
```

La commande `tlapm SeuilRefine.tla` prouve ses 17 obligations.

Le lemme `Refinement` est un *refinement mapping* ordinaire, sans `\EE` : `Seuil(last + 1)` est l'instance de la spécification où `seuil` est remplacée par `last + 1`. Le théorème s'en déduit en trois étapes, et la dernière est l'introduction.

`EEIntro` est un *pragma* : un nom défini dans le module `TLAPS`, que l'on cite dans un `BY` pour choisir la méthode de preuve, comme `PTL`. tlapm compare le but `\EE seuil : Seuil(seuil)!Spec` avec le fait `<1>2` et trouve lui-même le témoin `last + 1`.

Aucun état n'est répété dans la figure 5. L'introduction n'utilise pas la liberté d'ajouter des pas. À elle seule, elle ne fournira donc jamais le pas `Choose`.

### 3.2 L'élimination nomme une variable qui convient

Pour utiliser `\E c : P(c)`, on dit « soit `c` tel que `P(c)` », puis on prouve le but sans rien supposer d'autre sur `c`. La règle pour `\EE` est la même. L'étape `<1>1` ci-dessus en est un exemple. L'antécédent du but, `\EE last : Low(last)!Spec`, est remplacé par une variable neuve `last` et par l'hypothèse `Low(last)!Spec`.

La figure 6 explique pourquoi ce raisonnement est correct, et d'où viennent ses conditions.

![Figure 6. Le chemin d'une élimination](fig/fig6-elimination.svg)

*Figure 6. Le but est prouvé pour τ, mais il est demandé pour σ.*

Le comportement donné σ satisfait `\EE x : F(x)`. La définition fournit ρ et τ. Le lemme `F(x) => G` s'applique à τ et donne `G` pour τ. Il faut ensuite *revenir* à σ. Le retour change les valeurs de `x`, puis ajoute ou enlève des répétitions. La formule `G` doit donc garder sa valeur dans ces deux opérations.

La première exigence est celle de `\E` : le nom `x` n'apparaît pas dans `G`. La seconde est propre à `\EE` : `G` est insensible au bégaiement. Les hypothèses du contexte font le trajet inverse, de σ vers τ, et sont soumises aux deux mêmes conditions.

### 3.3 Première condition : le but et les hypothèses sont insensibles au bégaiement

Les formules temporelles usuelles sont insensibles au bégaiement : prédicats d'état, `[][A]_v`, `<><<A>>_v`, `WF`, `SF`, et tout ce que l'on construit à partir d'elles avec les opérateurs logiques et temporels. Une action comme `y' = y` ne l'est pas. Dans un contexte temporel, elle parle du premier pas du comportement, et ce pas change quand on insère une répétition.

Le module `Refus` contient un contre-exemple. La formule `Avant(x)` est le corps de la formule 4 du chapitre 2 :

```tla
Avant(x) == x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x, y>>
```

Tant que `x` vaut 0, un pas ne change pas `y`. Pour toute variable `x`, `Avant(x)` implique donc `y' = y`, et tlapm prouve ce lemme. Or `\EE x : Avant(x)` est vraie de tout comportement. Si l'élimination acceptait le but `y' = y`, cette formule serait un théorème : aucune variable ne changerait jamais, et l'on en tirerait `FALSE`. La figure 7 présente l'origine de l'erreur.

![Figure 7. Une action change de valeur quand on insère un pas](fig/fig7-contre-exemple-action.svg)

*Figure 7. Le lemme est vrai de τ ; le but est faux de σ.*

tlapm refuse l'étape, avec ce message :

```text
The rule EEElim does not apply: the goal
    y' = y
is not invariant under stuttering: it is an action-level formula
```

La même condition porte sur *toutes* les hypothèses en vigueur, même celles que l'étape ne cite pas. Un fait cité a pu être prouvé à l'aide d'une hypothèse non citée. Il n'est vrai de τ que si cette hypothèse l'est aussi. En pratique, on élimine donc les `\EE` au début de la preuve, avant de descendre dans une étape qui suppose une action, comme `ASSUME Next`.

### 3.4 Seconde condition : une variable primée dans `ENABLED` demande une variable pour témoin

`ENABLED A` signifie qu'il existe un état suivant possible. Les variables primées de `A` y sont donc liées par une quantification implicite. Remplacer `x` par une expression, à l'intérieur de `ENABLED`, peut changer le sens. Lamport le signale pour les refinement mappings [TLA, p. 38].

Le module `Refus` contient aussi ce contre-exemple. La formule `ENABLED (x' # x /\ y' = y)` est toujours vraie, car on peut toujours changer `x` sans changer `y`. Remplaçons `x` par `y` dans son texte. On obtient `ENABLED (y' # y /\ y' = y)`, qui est toujours fausse. L'instance « avec `y` pour `x` » de la formule suivante est donc un théorème, alors que la formule elle-même est fausse :

```tla
THEOREM Bloque == \EE x : []~ENABLED (x' # x /\ y' = y)
```

tlapm refuse l'introduction, et prouve la négation de cette formule (théorème `Contraire` du même module). L'erreur vient de la rencontre de `y'`, déjà présente dans l'action, et du nouveau `y'` mis à la place de `x'`. D'où la condition exacte : si `x` est primée dans l'action `A` d'un `ENABLED A`, le témoin doit être une *variable déclarée*, et cette variable ne doit pas être primée dans `A`. Une autre variable `z` serait un témoin permis. L'étape demanderait alors le fait `[]~ENABLED (z' # z /\ y' = y)`, qui est faux : aucun théorème faux n'en sort. Le module `TemoinVariable` contient les trois cas.

Cette condition se rencontre avec l'équité, puisque `WF_v(A)` contient `ENABLED <<A>>_v`. Deux situations se présentent.

- *Le témoin est une variable*, par exemple l'historique `h` du chapitre suivant. L'introduction s'applique directement. Le module `MemoireEquite` en donne un exemple.
- *Le témoin est une expression.* Il faut alors une seconde forme de la règle. On déclare une variable neuve `w`, on la suppose égale à l'expression dans tous les états, et on prouve la formule pour `w`.

Le module `SeuilEquite` traite ainsi le quiz avec équité faible :

```tla
<1>1. ASSUME NEW VARIABLE last PROVE LowFair(last) => \EE seuil : SeuilFair(seuil)
  <2>1. ASSUME NEW VARIABLE w
        PROVE  LowFair(last) /\ [](w = last + 1) => SeuilFair(w)
    BY Refinement, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, EEElim
```

La variable `w` est une vraie variable, et `ENABLED` garde son sens. L'hypothèse `[](w = last + 1)` indique le témoin à tlapm.

### 3.5 Ce que chaque règle accepte

Les exemples précédents suffisent pour imiter une preuve. Le tableau 2 rassemble ce que tlapm accepte, pour le lecteur qui en écrit une.

| Règle | But | Ce que l'on cite |
|---|---|---|
| `EEIntro`, première forme | `\EE x : F(x)` | un fait `F(t)` ; tlapm trouve `t` |
| `EEIntro`, seconde forme | `\EE x : F(x)` | une étape ou un lemme `ASSUME NEW VARIABLE w PROVE [](w = t) => F(w)` |
| `EEElim`, avec `SUFFICES` | `G`, remplacé par `ASSUME NEW VARIABLE x, F(x) PROVE G` | le fait `\EE x : F(x)` |
| `EEElim`, avec une étape ou un lemme | `G` | le fait `\EE x : F(x)`, et `ASSUME NEW VARIABLE x PROVE F(x) => G` |
| `AAElim` | `F(t)` | un fait `\AA x : F(x)`, comme les théorèmes de la bibliothèque |
| `AAIntro`, pour écrire une bibliothèque | `\AA x : F(x)` | une étape ou un lemme `ASSUME NEW VARIABLE x PROVE F(x)` |

*Tableau 2. Ce que demande chaque règle. La condition de la section 3.4 porte aussi sur le `t` d'`AAElim`.*

Trois précisions valent pour toutes les règles.

- L'antécédent du but compte comme un fait cité. C'est pourquoi l'étape `<1>1` de `SeuilRefine` s'écrit `BY EEElim`, sans autre fait.
- Un `BY` qui cite une de ces règles ne peut pas citer un autre prouveur, comme `PTL`. On écrit deux étapes.
- Il n'est pas nécessaire de citer les définitions avec `DEF` : tlapm les remplace lui-même.

L'annexe B donne l'énoncé exact de chaque règle, et l'annexe C les théorèmes de la bibliothèque. La section 7.3 aide à choisir une variable auxiliaire.

### 3.6 Pour `QuizHigh`, aucun témoin n'est une fonction de l'état

Nous pouvons maintenant préciser l'échec annoncé au chapitre 1. Pour appliquer `EEIntro` à `QuizHigh`, il faudrait exprimer `shown` et `secret` avec `x` et `last`. Le programme `code/recherche/variantes.py` cherche une telle fonction parmi *toutes* les fonctions des états de la réalisation vers les valeurs de la variable cachée. Il le fait pour les nombres 1 à 3, puis 1 à 4, et pour chaque choix de variables auxiliaires. Le tableau 3 donne le résultat ; « oui » signifie qu'une telle fonction existe.

| Spécification | aucune | h | p | s | h, p | h, s | p, s | h, p, s |
|---|---|---|---|---|---|---|---|---|
| `QuizSeuil` | oui | oui | oui | oui | oui | oui | oui | oui |
| `QuizMemoire` | non | **oui** | non | non | oui | oui | non | oui |
| `QuizAnnonce` | non | non | **oui** | non | oui | non | oui | oui |
| `QuizPret` | non | non | non | **oui** | non | oui | oui | oui |
| `QuizHigh` | non | non | non | non | non | non | non | **oui** |

*Tableau 3. Existence d'un refinement mapping selon les variables ajoutées : h, historique ; p, prophétie ; s, bégaiement. Résultat exécuté, le même pour 3 et pour 4 nombres.*

Chaque spécification intermédiaire, sauf la première, demande exactement une variable, et `QuizHigh` demande les trois. Ce résultat porte sur de petites instances et sur les variables auxiliaires de notre preuve. L'annexe G.5 démontre à la main que la première colonne est exacte en général.

**Conséquence pratique.** `EEElim` nomme ce que cache une hypothèse, et `EEIntro` donne ce que cache le but. Quand aucun témoin n'est une fonction de l'état, on ne change pas de règle : on enrichit l'état. C'est l'objet des trois chapitres suivants.

## 4. L'historique : une variable calculée à partir du passé

Ce chapitre traite la première raison d'échec, sur `QuizMemoire`. C'est la variable auxiliaire la plus simple, et son théorème s'applique sans condition. Le texte présente le problème, le module `AuxHistory`, la preuve, puis la raison pour laquelle l'ajout est sans danger. Les chapitres 5 et 6 suivent le même ordre.

### 4.1 Un même état pour deux passés

`QuizMemoire` garde l'ensemble des nombres affichés, et choisit le nombre au moment de l'afficher :

```tla
Init  == x = 0 /\ shown = {}
Show  == /\ x = 0 /\ x' \in Nat \ {0} /\ x' \notin shown
         /\ shown' = shown \cup {x'}
Clear == x # 0 /\ x' = 0 /\ shown' = shown
```

La figure 8 présente deux comportements de la réalisation qui aboutissent au même état.

![Figure 8. Deux passés, un même état](fig/fig8-deux-passes.svg)

*Figure 8. Une fonction de l'état ne peut pas rendre deux valeurs différentes.*

Après 1 puis 5, et après 4 puis 5, `x` et `last` valent 5. Mais `shown` doit valoir `{1, 5}` dans un cas et `{4, 5}` dans l'autre. Aucune expression en `x` et `last` ne convient. L'expression `1..last`, par exemple, contient tous les nombres affichés, mais aussi des nombres qui ne l'ont jamais été : un pas `Show` ajouterait alors plusieurs éléments d'un coup. tlapm refuse cette tentative (théorème `SansHistorique` du module `NegVariantes`).

### 4.2 Le module `AuxHistory` calcule une valeur à chaque changement

Une *variable d'historique* est une variable dont la valeur se calcule à partir du passé des autres. Le module `AuxHistory` demande deux opérateurs constants, c'est-à-dire qui ne dépendent que de leurs arguments :

- `Init(u)` : la valeur initiale de `h`, si `u` est la valeur initiale de la variable observée ;
- `Update(u, w, h)` : la nouvelle valeur de `h` après un pas où la variable observée passe de `u` à `w`.

Pour le quiz, l'historique est d'abord vide, et chaque nombre affiché s'y ajoute :

```tla
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w # 0 THEN h \cup {w} ELSE h
```

Le module définit alors la formule `History(v, h)`, où `v` est la variable observée :

```tla
HistoryInit(v, h) == h = Init(v)
HistoryNext(v, h) == v' # v /\ h' = Update(v, v', h)
History(v, h)     == HistoryInit(v, h) /\ [][HistoryNext(v, h)]_<<h, v>>
```

La conjonction `v' # v` impose que `h` ne change jamais seule : elle change dans le même pas que `v`, et seulement alors. La figure 9 présente le calcul.

![Figure 9. L'historique se calcule de gauche à droite](fig/fig9-historique.svg)

*Figure 9. Chaque case de `h` a une seule valeur possible.*

### 4.3 La preuve ajoute une seule étape à celle du chapitre 3

Le module `MemoireRefine` contient la preuve complète, en 40 lignes et 24 obligations. Le premier lemme énonce que `h` existe :

```tla
LEMMA HistoryExists == \EE h : H!History(x, h)
BY H!HistoryExists, AAElim
```

Le théorème `HistoryExists` de la bibliothèque est `\AA v : \EE h : History(v, h)`. La règle `AAElim` y remplace `v` par la variable observée, ici `x`.

Le deuxième lemme est un raffinement ordinaire, où `h` joue le rôle de `shown`. Il ne contient aucun `\EE` :

```tla
LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h
  PROVE  Low(last)!Spec /\ H!History(x, h) => Mem(h)!Spec
<1>. DEFINE Inv  == /\ x \in Nat /\ last \in Nat
                    /\ h \subseteq Nat /\ \A i \in h : i =< last
            Step == [Low(last)!Next]_<<x, last>> /\ [H!HistoryNext(x, h)]_<<h, x>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, H!HistoryNext
<1>1. Low(last)!Init /\ H!HistoryInit(x, h) => Inv /\ Mem(h)!Init
  BY DEF Low!Init, Mem!Init, H!HistoryInit
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [Mem(h)!Next]_<<x, h>>
  BY DEF Mem!Next, Mem!Show, Mem!Clear
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Mem!Spec, H!History
```

L'hypothèse contient deux spécifications qui avancent ensemble, celle de la réalisation et celle de `h`. L'invariant les relie : tous les éléments de `h` sont au plus égaux à `last`. Un nombre plus grand que `last` n'est donc pas dans `h`, et c'est pourquoi la réalisation peut se contenter de `last`.

Le théorème assemble les lemmes :

```tla
THEOREM Implements == (\EE last : Low(last)!Spec) => \EE shown : Mem(shown)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE shown : Mem(shown)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE shown : Mem(shown)!Spec
  BY HistoryExists, EEElim
<1>3. Mem(h)!Spec  BY <1>1, <1>2, Refinement, PTL
<1>. QED BY <1>3, EEIntro
```

Le tableau 4 en donne la lecture.

| Étape | Lecture |
|---|---|
| `<1>1` | Soit `last` une variable interne de la réalisation. |
| `<1>2` | Un historique existe : soit `h` cet historique. |
| `<1>3` | Avec `h` pour `shown`, la spécification est satisfaite. |
| `QED` | Donc il existe une ligne `shown` qui convient. |

*Tableau 4. La preuve avec un historique.*

La différence avec la preuve du chapitre 3 tient dans l'étape `<1>2`. Le témoin final est la variable `h`, qui n'existait pas dans la réalisation.

### 4.4 L'ajout de `h` ne change rien à ce que l'on prouve

On peut craindre qu'une hypothèse ajoutée, ici `H!History(x, h)`, rende la preuve facile parce qu'elle est contradictoire ou parce qu'elle restreint `x`. Deux raisons l'excluent.

La première est l'énoncé même du théorème : `\AA v : \EE h : History(v, h)` n'a pas de prémisse. *Tout* comportement de `v` admet un historique, et aucun n'est écarté.

La seconde se lit sur la figure 9. La valeur initiale de `h` est donnée par `Init`, et chaque valeur suivante par `Update`, à partir de valeurs déjà connues. Le calcul ne peut ni échouer ni imposer quoi que ce soit à `x`.

tlapm prouve cette propriété pour le quiz, dans le module `AjoutSansDanger` :

```tla
THEOREM AjoutHistorique ==
  ASSUME NEW VARIABLE last
  PROVE  Low(last)!Spec <=> \EE h : Low(last)!Spec /\ H!History(x, h)
```

Ajouter `h`, puis la cacher, redonne la spécification de départ. C'est la définition d'une variable auxiliaire chez Lamport [TLA, p. 37]. La section 7.6 montre, sur un exemple publié, ce que l'on risque quand cette équivalence n'est pas prouvée.

### 4.5 Limites et précautions

- *Tout ce dont `Update` a besoin doit être dans la variable observée.* `Update` est un opérateur constant et ne peut pas mentionner `last`. On observe alors le couple `<<x, last>>`. Dans `Update`, `w[1]` est la nouvelle valeur de `x`, et `w[2]` celle de `last`. La section 7.3 en donne un exemple complet.
- *Un changement invisible n'est pas compté.* `h` ne réagit qu'aux changements de la variable observée. Si la réalisation peut faire un pas important sans la changer, il faut ajouter au tuple une variable que ce pas change.
- *Le moment de la mise à jour compte.* Avec plusieurs variables auxiliaires, `h` doit changer dans le pas où la variable cachée change (module `MaxRefine` des exemples).

**Conséquence pratique.** Quand la spécification garde une information que la réalisation ne garde pas, on donne `Init` et `Update`. Le théorème s'applique sans condition à prouver.

## 5. La prophétie : une variable qui annonce une valeur future

Ce chapitre traite la deuxième raison d'échec, sur `QuizAnnonce`. La différence principale avec l'historique est une condition à prouver.

### 5.1 La spécification choisit avant la réalisation

Dans `QuizAnnonce`, le nombre suivant est choisi dès que le tableau est effacé. Aucun pas n'est ajouté : le choix a lieu pendant le pas `Clear`.

```tla
Init  == x = 0 /\ secret \in Nat \ {0}
Show  == x = 0 /\ x' = secret /\ secret' = 0
Clear == x # 0 /\ x' = 0 /\ secret' \in Nat \ {0}
```

La réalisation ne choisit le nombre qu'au pas `Show` suivant. Quand le tableau est vide et que `last` vaut 5, le prochain nombre peut être 6, 8 ou 100. L'état ne le dit pas, et le passé non plus. Une expression comme `last + 1` ne convient que par coïncidence, et tlapm la refuse (théorème `SansProphetie` du module `NegVariantes`).

### 5.2 Prédire est possible parce que le comportement est donné en entier

Une *variable de prophétie* est une variable dont la valeur s'accorde avec un pas futur. Aucun programme ne pourrait la calculer pendant l'exécution. Mais `\EE p : F` n'affirme pas qu'un programme calcule `p`. La formule parle d'un comportement complet, donné de l'état initial à l'infini. Pour remplir la case de `p` dans un état, on lit la suite de la ligne `x`, comme sur la figure 10.

![Figure 10. La prédiction se lit dans la suite du comportement](fig/fig10-prophetie.svg)

*Figure 10. Chaque flèche va du nombre affiché vers la dernière case de `p` qui le prédit.*

La valeur de `p` reste la même jusqu'au pas qu'elle prédit, et ce pas la remplace par la prédiction suivante. La ligne `secret` s'en déduit : elle vaut `p` quand le tableau est vide, et 0 pendant l'affichage.

Le dernier état illustre un cas particulier. Si plus aucun nombre n'est affiché, rien ne détermine `p`. Le théorème dit seulement que sa valeur est dans l'ensemble des prédictions, et la preuve doit rester valable dans ce cas.

### 5.3 Le module `AuxProphecy` demande qu'une prédiction convenable existe

Le module `AuxProphecy` demande un ensemble constant et deux opérateurs constants. Un pas fait passer la variable observée de `u` à `w`.

- `Values` : l'ensemble des prédictions possibles ;
- `Uses(u, w)` : ce pas est celui que l'on prédit ;
- `Good(i, u, w)` : la prédiction `i` s'accorde avec ce pas.

```tla
P == INSTANCE AuxProphecy WITH
       Values <- Nat \ {0},
       Uses   <- LAMBDA u, w : w # 0,
       Good   <- LAMBDA i, u, w : w = i
```

Voici la formule obtenue. À chaque pas qui utilise la prédiction, `p` s'accorde avec ce pas et reçoit une nouvelle valeur ; sinon, elle ne change pas.

```tla
ProphecyInit(p)    == p \in Values
ProphecyNext(v, p) == /\ v' # v
                      /\ IF Uses(v, v') THEN Good(p, v, v') /\ p' \in Values
                                        ELSE p' = p
Prophecy(v, p)     == ProphecyInit(p) /\ [][ProphecyNext(v, p)]_<<p, v>>
```

Contrairement à un historique, une telle variable n'existe pas toujours. Si `Values` était `1..9` et si la réalisation affichait 10, aucune prédiction ne s'accorderait avec ce pas. Supposer `Prophecy(x, p)` reviendrait alors à interdire ce comportement, et la preuve ne vaudrait plus pour tous. Le théorème a donc une prémisse :

```tla
PossibleInit    == Values # {}
PossibleNext(v) == Uses(v, v') => \E i \in Values : Good(i, v, v')
Possible(v)     == PossibleInit /\ [][PossibleNext(v)]_v
```

```tla
THEOREM ProphecyExists == \AA v : Possible(v) => \EE p : Prophecy(v, p)
```

`Possible(v)` demande que l'ensemble des prédictions ne soit pas vide, et que chaque pas prédit s'accorde avec au moins une prédiction. Elle porte sur chaque pas séparément. C'est donc une propriété de sûreté, qui se prouve comme un invariant.

### 5.4 L'existence de `p` se déduit de la réalisation

Le module `AnnonceRefine` contient la preuve, en 48 lignes et 35 obligations. L'existence de `p` demande maintenant une preuve de `Possible(x)`, à partir de la réalisation :

```tla
LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE last PROVE Low(last)!Spec => \EE p : P!Prophecy(x, p)
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)  BY P!ProphecyExists, AAElim
<1>2. P!PossibleInit  BY DEF P!PossibleInit
<1>3. [Low(last)!Next]_<<x, last>> => [P!PossibleNext(x)]_x
  BY DEF Low!Next, Low!Show, Low!Clear, P!PossibleNext
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible
```

L'étape `<1>3` contient toute la condition : quand la réalisation affiche un nombre, il est dans `Nat \ {0}`. Avec `Values <- 1..9`, c'est elle qui échoue (théorème `TropPeu` du module `NegVariantes`).

La correspondance traduit `p` en `secret` :

```tla
secretBar(p) == IF x = 0 THEN p ELSE 0
```

Le lemme de raffinement a la même forme qu'au chapitre 4. Son invariant ne contient que les types :

```tla
Inv  == x \in Nat /\ last \in Nat /\ p \in Nat \ {0}
```

Le théorème a une étape de plus, `<1>2`, puisque l'existence de `p` dépend de la réalisation :

```tla
<1>2. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(x, p)
               PROVE  \EE secret : Ann(secret)!Spec
  BY <1>2, EEElim
<1>4. Ann(secretBar(p))!Spec  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
```

Le témoin final n'est plus une variable, mais l'expression `secretBar(p)`.

### 5.5 Limites et précautions

- *Une prédiction jamais utilisée peut être mauvaise.* Ici, la spécification accepte n'importe quel nombre non nul dans `secret`, et il n'y a rien à faire. Si elle est plus exigeante, la correspondance doit corriger la valeur. Le module `TicketRefine` des exemples écrit `IF p > last THEN p ELSE last + 1`.
- *Une seule prédiction est ouverte à la fois.* Si plusieurs choix sont en attente, un pour chaque message par exemple, on emploie `AuxProphecyArray`, qui donne une prédiction par indice.
- *L'ajout reste sans danger*, une fois `Possible` prouvée. Le théorème `AjoutProphetie` du module `AjoutSansDanger` l'énonce pour le quiz.

**Conséquence pratique.** Quand la spécification choisit plus tôt que la réalisation, on dit ce que l'on prédit (`Values`), à quel moment (`Uses`) et avec quel critère (`Good`). On prouve ensuite que tout choix de la réalisation est dans `Values`.

## 6. Le bégaiement : une variable qui ajoute des pas

Ce chapitre traite la troisième raison d'échec, sur `QuizPret`. Des trois cas du quiz, c'est le seul où la répétition d'états de l'équation (49) est nécessaire.

### 6.1 La spécification fait un pas que la réalisation ne fait pas

Dans `QuizPret`, un pas interne `Prepare` précède chaque affichage :

```tla
Init    == x = 0 /\ pret = FALSE
Prepare == x = 0 /\ pret = FALSE /\ pret' = TRUE /\ x' = x
Show    == x = 0 /\ pret = TRUE /\ x' \in Nat \ {0} /\ pret' = FALSE
Clear   == x # 0 /\ x' = 0 /\ pret' = FALSE
```

Entre l'effacement et l'affichage suivant, `pret` doit valoir `FALSE`, puis `TRUE`. Or la réalisation n'a qu'un seul état où le tableau est vide. L'obstacle n'est plus de connaître la bonne valeur, mais d'avoir assez d'états. Ni un historique ni une prophétie ne peuvent aider, car elles ne changent que dans les pas où `x` change.

### 6.2 Un compteur dit combien de pas restent à insérer

Une *variable de bégaiement* est un compteur `s`. Tant que `s` n'est pas nul, `x` ne change pas et `s` décroît de 1. Quand `s` est nul, `x` peut changer, et le compteur repart. Le module `AuxStuttering` demande deux opérateurs constants :

- `InitCount(u)` : le nombre de pas à insérer au début ;
- `Count(u, w)` : le nombre de pas à insérer après un pas où la variable observée passe de `u` à `w`.

Pour le quiz, on insère un pas au début et un pas après chaque effacement. Un booléen suffirait donc ; le compteur sert aux spécifications qui font plusieurs pas internes de suite.

```tla
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 1,
       Count     <- LAMBDA u, w : IF w = 0 THEN 1 ELSE 0
```

La figure 11 présente le résultat.

![Figure 11. Un pas inséré chaque fois que le tableau devient vide](fig/fig11-begaiement.svg)

*Figure 11. En haut, le comportement de départ ; en bas, le même avec les pas insérés.*

Chaque état où `x` devient 0 est dédoublé. Dans le premier exemplaire, `s` vaut 1 ; dans la copie, 0. La ligne `pret` se calcule alors dans chaque état : elle est vraie quand le tableau est vide et que `s` est nul.

La formule du module dit exactement cela :

```tla
AfterInit(x, s) == s = InitCount(x)
AfterNext(x, s) == \/ s = 0 /\ x' # x /\ s' = Count(x, x')
                   \/ s # 0 /\ x' = x /\ s' = s - 1
After(x, s)     == /\ AfterInit(x, s)
                   /\ [][AfterNext(x, s)]_<<s, x>>
                   /\ []<>(s = 0)
```

Les deux disjonctions sont un pas de la réalisation et un pas inséré. La dernière ligne garantit que chaque décompte se termine ; elle sert dans les preuves d'équité.

### 6.3 Un pas inséré devient un pas `Prepare`

Le module `PretRefine` contient la preuve, en 42 lignes et 29 obligations. Le théorème de la bibliothèque a une prémisse, `Countable(x)` : les nombres de pas à insérer sont des entiers naturels. Elle est immédiate ici.

```tla
LEMMA StutterExists == \EE s : S!After(x, s)
<1>1. S!Countable(x) => \EE s : S!After(x, s)  BY S!AfterExists, AAElim
<1>2. S!CountableInit(x) /\ S!CountableNext(x)
  BY DEF S!CountableInit, S!CountableNext
<1>. QED BY <1>1, <1>2, PTL DEF S!Countable
```

Le raffinement utilise la correspondance `x = 0 /\ s = 0` pour `pret` :

```tla
LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE s
  PROVE  Low(last)!Spec /\ S!After(x, s) => Pret(x = 0 /\ s = 0)!Spec
```

Examinons ce qui se passe pendant un pas inséré. La formule de `s` impose `x' = x`. Or les actions `Show` et `Clear` de la réalisation changent toutes deux `x`. Le pas inséré n'est donc ni l'une ni l'autre, et `last` ne change pas. Pour la réalisation, c'est un pas de bégaiement, permis par `[Low(last)!Next]_<<x, last>>`. Pour la spécification, `s` passe de 1 à 0, donc `pret` passe de `FALSE` à `TRUE` : c'est un pas `Prepare`.

Le théorème a la même forme que celui du chapitre 4, avec `StutterExists` à la place de `HistoryExists`.

### 6.4 L'ajout de pas ne change la valeur d'aucune formule insensible au bégaiement

Insérer un pas modifie le comportement, ce que ne faisaient ni `h` ni `p`. Mais `x` et `last` ont, dans l'état ajouté, les mêmes valeurs que dans l'état précédent. Une formule insensible au bégaiement a donc la même valeur avant et après. C'est le cas de la réalisation, y compris de ses conditions d'équité, et de l'énoncé à prouver. Seule une formule d'action peut changer de valeur, et c'est pourquoi l'élimination la refuse (section 3.3). Le théorème `AjoutBegaiement` du module `AjoutSansDanger` énonce l'absence d'effet pour le quiz.

### 6.5 Limites et précautions

- *Le tuple observé doit contenir toutes les variables qui peuvent changer seules*, visibles, internes ou auxiliaires. La formule garantit que la variable observée ne change pas pendant un pas inséré. Elle ne dit rien d'une variable absente du tuple. Dans le quiz, `last` peut être omise parce qu'elle ne change qu'avec `x`.
- *Un pas inséré ne sépare pas deux changements visibles.* Si la réalisation change deux variables visibles en un pas, et la spécification en deux pas, l'état intermédiaire est visible et l'énoncé est faux (module `NegMisuse` des exemples).
- *Autres formes d'insertion.* `BeforeExists` insère des pas avant un changement plutôt qu'après. `AuxStutterSet` insère un pas par élément d'un ensemble fini. `AuxClock` donne une variable qui change indéfiniment, même quand la réalisation est arrêtée.

**Conséquence pratique.** Quand la spécification fait plus de pas que la réalisation, on compte ces pas. La correspondance utilise ensuite le compteur pour distinguer les copies d'un même état.

## 7. Les trois variables ensemble : une preuve courte et une forme à recopier

Ce chapitre réunit les trois variables pour `QuizHigh`. La preuve obtenue est celle que les parties III et IV suivent dans le programme. Le chapitre en tire une aide au choix des variables auxiliaires, une forme générale et la liste des erreurs à éviter. Il se termine par un exemple publié, dont les variables auxiliaires n'avaient été justifiées que sur papier.

### 7.1 La correspondance et le lemme de raffinement combinent ceux des chapitres précédents

Le module `QuizRefine` du dépôt reprend, aux commentaires près, les trois instances `H`, `P` et `S` et les trois lemmes d'existence des chapitres 4, 5 et 6. Aucune des trois variables ne dépend des deux autres. `h` et `s` existent pour tout comportement de `x`. `p` existe pour tout comportement de `x` permis par la réalisation, puisque celle-ci satisfait `Possible(x)`. Seule la correspondance est nouvelle :

- `shown` est `h` ;
- `secret` est `secretBar(p, s)`, défini par :

```tla
secretBar(p, s) == IF x = 0 /\ s = 0 THEN p ELSE 0
```

La condition `x = 0 /\ s = 0` est la variable `pret` du chapitre 6, et `p` est la prédiction du chapitre 5. La figure 12 présente un comportement complet.

![Figure 12. Les trois variables auxiliaires et les deux variables cachées](fig/fig12-trois-variables.svg)

*Figure 12. Les lignes vertes se calculent, colonne par colonne, à partir des lignes supérieures.*

La lecture verticale donne la correspondance. Dans la colonne 3, le tableau vient d'être effacé : `s` vaut 1, donc `secret` vaut 0. Dans la colonne 4, `s` vaut 0, et `secret` prend la valeur prédite, 5. Le passage de 3 à 4 est un pas `Choose`. La lecture horizontale montre que chaque pas de la ligne `x` est un pas permis par `QuizHigh`.

**Le lemme de raffinement.** C'est un raffinement ordinaire, sans aucun `\EE`. Il suppose les quatre spécifications qui avancent ensemble.

```tla
LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE p, NEW VARIABLE s
  PROVE  /\ Low(last)!Spec /\ H!History(x, h) /\ P!Prophecy(x, p) /\ S!After(x, s)
         => High(h, secretBar(p, s))!Spec
<1>. DEFINE Inv == /\ x \in Nat /\ last \in Nat /\ s \in {0, 1} /\ (x # 0 => s = 0)
                   /\ p \in Nat \ {0}
                   /\ h \subseteq Nat /\ \A i \in h : i =< last
            Step == /\ [Low(last)!Next]_<<x, last>>
                    /\ [H!HistoryNext(x, h)]_<<h, x>>
                    /\ [P!ProphecyNext(x, p)]_<<p, x>>
                    /\ [S!AfterNext(x, s)]_<<s, x>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, H!HistoryNext, P!ProphecyNext, S!AfterNext
<1>1. /\ Low(last)!Init /\ H!HistoryInit(x, h) /\ P!ProphecyInit(p) /\ S!AfterInit(x, s)
      => Inv /\ High(h, secretBar(p, s))!Init
  BY DEF Low!Init, High!Init, H!HistoryInit, P!ProphecyInit, S!AfterInit, secretBar
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [High(h, secretBar(p, s))!Next]_<<x, h, secretBar(p, s)>>
  BY DEF High!Next, High!Choose, High!Show, High!Clear, secretBar
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL
         DEF Low!Spec, High!Spec, H!History, P!Prophecy, S!After
```

L'invariant `Inv` est la réunion des trois invariants précédents. Trois faits suffisent, comme dans tout raffinement : l'état initial (`<1>1`), la conservation de l'invariant (`<1>2`) et la traduction de chaque pas (`<1>3`). Les prouveurs du premier ordre les établissent.

### 7.2 Le théorème : quatre éliminations, puis une introduction

Voici la preuve de `Implements` ; le tableau 5 la lit étape par étape.

```tla
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY HistoryExists, EEElim
<1>3. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
<1>4. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(x, p)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY <1>3, EEElim
<1>5. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY StutterExists, EEElim
<1>6. High(h, secretBar(p, s))!Spec  BY <1>1, <1>2, <1>4, <1>5, Refinement, PTL
<1>. QED BY <1>6, EEIntro
```

| Étape | Lecture | Règle |
|---|---|---|
| `<1>1` | Soit `last` la variable interne de la réalisation. | élimination |
| `<1>2` | Un historique de `x` existe ; nommons-le `h`. | élimination |
| `<1>3` | Une prophétie existe, parce que la réalisation satisfait `Possible(x)`. | `PTL` |
| `<1>4` | Nommons-la `p`. | élimination |
| `<1>5` | Un compteur existe ; nommons-le `s`. | élimination |
| `<1>6` | Avec `h` pour `shown` et `secretBar(p, s)` pour `secret`, la spécification est satisfaite. | `PTL` |
| `QED` | Donc les deux variables cachées existent. | introduction |

*Tableau 5. La preuve complète de `Implements`.*

Le but est le même du début à la fin. Chaque élimination ajoute une variable et une hypothèse. La dernière étape donne deux témoins à la fois : une variable et une expression.

La suite du rapport suit deux de ces étapes à l'intérieur de tlapm : `<1>2`, qui est une élimination, et `QED`, qui est une introduction.

Le module entier compte 113 lignes, dont 68 hors commentaires et séparateurs, et 54 obligations. Le module `NegQuiz` reprend une étape du raffinement en retirant tour à tour chacune des trois variables. Ses trois théorèmes sont faux, et tlapm les refuse tous.

### 7.3 La forme générale à recopier

**Choisir les variables auxiliaires.** On écrit la correspondance avec les seules variables de la réalisation, puis le lemme de raffinement. Quand une obligation de ce lemme échoue, le tableau 6 aide à trouver ce qui manque.

| Ce que l'on constate | Ce qui manque | Remède | Section |
|---|---|---|---|
| L'obligation échoue dans un état que la réalisation n'atteint jamais | un invariant | renforcer `Inv`, sans variable auxiliaire | 3.1 |
| Deux passés mènent au même état et demandent deux valeurs différentes | le passé | `AuxHistory` | 4.1 |
| La valeur dépend d'un choix que la réalisation fera plus tard | l'avenir | `AuxProphecy` | 5.1 |
| Un pas de la réalisation correspond à plusieurs pas de la spécification | un état intermédiaire | `AuxStuttering` | 6.1 |

*Tableau 6. Lire l'échec d'une obligation de raffinement.*

Nous conseillons d'essayer dans cet ordre. L'invariant vient d'abord, car il n'ajoute aucune variable. L'historique vient ensuite, car son théorème n'a pas de condition à prouver. Plusieurs lignes peuvent s'appliquer ensemble, comme dans le quiz. L'annexe C.1 donne les autres modules et la condition à prouver pour chacun.

**Recopier la forme.** Le module `Canevas` donne la forme générale, remplie avec `QuizMemoire`. `m` y désigne la variable interne de la réalisation, et `y` celle de la spécification. `Update` y lit la variable interne, ce qui est le cas général : la variable observée est le couple `<<x, m>>`, et le nombre ajouté est `w[2]`, la nouvelle valeur de `m`.

```tla
Low(m)  == INSTANCE QuizLow WITH last <- m
High(y) == INSTANCE QuizMemoire WITH shown <- y

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w[1] # 0 THEN h \cup {w[2]} ELSE h

ybar(m, h) == h

LEMMA Refinement ==
  ASSUME NEW VARIABLE m, NEW VARIABLE h
  PROVE  Low(m)!Spec /\ H!History(<<x, m>>, h) => High(ybar(m, h))!Spec
...
THEOREM Implements == (\EE m : Low(m)!Spec) => \EE y : High(y)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE m, Low(m)!Spec
               PROVE  \EE y : High(y)!Spec
  BY EEElim
<1>2. \EE h : H!History(<<x, m>>, h)
  BY H!HistoryExists, AAElim
<1>3. SUFFICES ASSUME NEW VARIABLE h, H!History(<<x, m>>, h)
               PROVE  \EE y : High(y)!Spec
  BY <1>2, EEElim
<1>4. High(ybar(m, h))!Spec
  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
```

Pour un autre système, on change les deux instances, `Init`, `Update`, la correspondance `ybar` et la preuve de `Refinement`. Le théorème reste le même.

L'étape `<1>2` est écrite dans le théorème lui-même, parce que `m` n'est déclarée que là. La forme montrée convient à un raffinement sans équité, avec un historique. Une prophétie demande en plus l'étape qui prouve `Possible` (section 5.4). Avec équité, la dernière étape peut demander la seconde forme d'`EEIntro` (section 3.4). Si une variable auxiliaire est définie à partir d'une autre, on introduit celle-ci d'abord, et on la place dans le tuple observé par la seconde.

### 7.4 Autres usages de `\EE`

**Transférer une propriété.** Un raffinement sert à prouver des propriétés de la réalisation en raisonnant sur la spécification. Le module `QuizProps` prouve qu'un nombre effacé ne revient jamais :

```tla
JamaisDeux(n) == [](x = n /\ x # 0 => [](x = 0 => [](x # n)))
```

La preuve porte sur `QuizHigh`, où `shown` rend la propriété évidente. Elle passe ensuite à la réalisation en une étape :

```tla
THEOREM Bas ==
  ASSUME NEW n
  PROVE  (\EE last : Low(last)!Spec) => JamaisDeux(n)
BY Implements, Haut, PTL
```

Une propriété transférée ne mentionne que les variables visibles. Les modules `MinMaxProps` et `DiskProps` des exemples transfèrent aussi des propriétés de vivacité.

**Composer deux raffinements.** Le raffinement est transitif, même quand chaque niveau cache des variables. Dans le module `Chain` des exemples, `Ring => FIFO` découle de `Ring => TwoStage` et de `TwoStage => FIFO` en une étape, par `PTL`.

**Traiter l'équité.** Les variables auxiliaires sont les mêmes ; seule la dernière étape peut changer (section 3.4). Voir `HourRefine` et `DiskRefine`.

**Plusieurs prédictions ouvertes.** `AuxProphecyArray` associe une prédiction à chaque élément d'un ensemble quelconque, même infini. Voir `SendSetUndoRefine` et `SnapStep2`.

**Énoncer la fermeture machine.** Un couple `(S, L)` est fermé machine si la propriété de vivacité `L` n'ajoute aucune contrainte de sûreté à `S` : tout préfixe fini d'un comportement de `S` se prolonge en un comportement de `S /\ L`. Les modules du dossier `7_machine_closure` l'expriment par une formule avec `\AA` et `\EE`. L'équivalence de cette formule avec la définition est un argument sur papier. Aucun outil ne l'a vérifiée.

### 7.5 Erreurs fréquentes

| Erreur | Effet | Remède |
|---|---|---|
| Éliminer un `\EE` dans une étape qui suppose une action | `EEElim` refuse : hypothèse sensible au bégaiement | Éliminer au premier niveau de la preuve |
| Oublier `AAElim` en citant un théorème de la bibliothèque | Les prouveurs du premier ordre sont appelés et échouent, sans signaler l'oubli | Citer `AAElim` |
| Citer `PTL` avec une règle de `\EE` dans le même `BY` | tlapm refuse | Écrire deux étapes |
| Oublier une variable dans le tuple donné à `AuxStuttering` | Le raffinement ne se prouve pas | Mettre toutes les variables qui peuvent changer seules |
| Prédire dans un ensemble trop petit | `Possible` ne se prouve pas | Élargir `Values` |
| Supposer qu'une prédiction inutilisée est juste | Le raffinement ne se prouve pas | Corriger la valeur dans la correspondance |
| Donner une expression pour une variable primée dans un `ENABLED`, donc souvent dans `WF` ou `SF` | `EEIntro` refuse | Seconde forme, avec `[](w = expression)` |
| Prouver un fait sur un pas *après* avoir supposé une formule temporelle | `PTL` ne l'utilise que dans l'état courant | Prouver ces faits dans un lemme séparé, comme `Refinement` |
| Citer un lemme `ASSUME NEW VARIABLE h` pour une variable d'un autre nom | `PTL` échoue : tlapm choisit l'instance du lemme d'après le nom (section 11.6) | Garder le même nom |
| Attendre `(\EE x : F) /\ (\EE x : G) => \EE x : F /\ G` | Énoncé faux (formule 6 du chapitre 2) | Nommer les deux variables séparément |

*Tableau 7. Aucune de ces erreurs ne mène à un théorème faux : l'étape n'est pas prouvée.*

Cette dernière affirmation dépend de la validité des règles, objet de la partie II, et de celle du programme, objet des parties III à V.

### 7.6 Un exemple publié : tlapm prouve que les variables ajoutées n'interdisent aucun comportement

Le quiz a été écrit pour illustrer la méthode. Cette section l'applique à un exemple que nous n'avons pas écrit : `locks_auxiliary_vars`, de la collection publique `tlaplus/Examples`. Elle présente ce que l'exemple prouve et ce qu'il laisse en dehors de TLAPS (7.6.1), une variante fausse (7.6.2), puis le théorème manquant et sa preuve (7.6.3). Les modules sont dans le dossier `8_published_locks` des exemples.

#### 7.6.1 Les théorèmes publiés partent d'un verrou déjà enrichi

Le module `Lock` décrit un verrou abstrait que deux processus se partagent. Un processus passe de `l0` à `l1` quand il demande le verrou, puis à `cs`, la section critique, quand il l'obtient, puis à `l2`. Il revient à `l0` quand il rend le verrou. La variable `lock` vaut 1 quand le verrou est libre et 0 quand il est pris. Une action porte le nom de la valeur de `pc` d'où elle part : le pas `l2` part d'un état où `pc[self]` vaut `"l2"`. Voici la prise et la restitution :

```tla
l1(self) == /\ pc[self] = "l1"
            /\ lock = 1
            /\ lock' = 0
            /\ pc' = [pc EXCEPT ![self] = "cs"]
...
l2(self) == /\ pc[self] = "l2"
            /\ lock' = 1
            /\ pc' = [pc EXCEPT ![self] = "l0"]
```

Le module `Peterson` décrit l'algorithme de ce nom. La prise du verrou y demande trois pas, `a1`, `a2` et `a3`. Deux variables s'ajoutent : `c`, qui contient les demandes, et `turn`, qui départage les processus. Au pas `a2`, un processus donne la priorité à l'autre : `turn' = Other(self)`.

L'auteur de l'exemple prouve d'abord que Peterson réalise le verrou, par un refinement mapping ordinaire. Il étudie ensuite l'autre sens : le verrou réalise Peterson. Deux obstacles connus se présentent. L'état de `Lock` ne contient pas `turn`, comme au chapitre 4, et deux pas manquent, comme au chapitre 6. Le module `LockHS` ajoute donc deux variables auxiliaires à `Lock`.

- `h_turn` est un historique, qui donne la valeur de `turn`.
- `s` insère deux pas après chaque pas `l1`. Hors insertion, `s` vaut `top`. Pendant une insertion, `s` est un enregistrement à trois champs : `id` nomme l'action, `ctxt` le processus, et `val` compte les pas qui restent, 2 puis 1.

Le tout forme la spécification `SpecHS`. Le module prouve alors deux théorèmes :

- `SpecHS => Spec` : `LockHS` réalise `Lock` ;
- `SpecHS => P!Spec` : `LockHS` réalise Peterson, où `P` est une instance de `Peterson`.

**Ce que ces théorèmes ne disent pas.** Tous deux partent de `SpecHS`, qui contient déjà les variables ajoutées. Pour conclure que *le verrou* réalise Peterson, il faut encore que tout comportement de `Lock` admette, après répétition de certains états, des valeurs de `h_turn` et de `s` qui satisfont `SpecHS`. C'est la condition de la section 4.4 : une variable auxiliaire ne doit rien interdire. Si `SpecHS` était équivalente à `FALSE`, les deux théorèmes seraient vrais, et ils n'apprendraient rien sur `Lock`.

L'auteur justifie ses ajouts par la méthode de l'article *Auxiliary Variables in TLA+*. Cet article explique pourquoi un ajout conforme à ses règles n'interdit aucun comportement, et renvoie les preuves à un article futur (section 9.6). L'auteur a aussi dû modifier le module `Stuttering` de l'article : sinon, un processus pourrait exécuter un pas inséré pour l'autre et fausser `h_turn`. `LockHS` prouve l'une des conditions des règles. Mais que `LockHS` les respecte toutes, et qu'elles soient justes, reste un argument sur papier.

#### 7.6.2 Une variante fausse conserve les 279 obligations prouvées

Nous avons modifié `LockHS` pour mesurer l'importance de cet écart. Le module `LockHSBad` ajoute une condition au pas qui rend le verrou :

```tla
procHS(self) ==
  \/ NoStutter(NoHistoryChange(l0(self)))
  \/ l1HS(self)
  \/ NoStutter(NoHistoryChange(cs(self)))
  \/ NoStutter(NoHistoryChange(l2(self)) /\ h_turn = 2)
```

`NoHistoryChange` dit que `h_turn` ne change pas pendant le pas. `NoStutter` dit que `s` ne change pas non plus, et qu'aucune insertion n'est en cours. `l1HS` est soit la prise du verrou, soit l'un des deux pas insérés qui la suivent. Seule la condition `h_turn = 2` est nouvelle. La figure 13 présente son effet.

![Figure 13. Le comportement que la variante LockHSBad ne permet plus](fig/fig13-verrou.svg)

*Figure 13. En haut, un comportement de `Lock` où seul le processus 2 agit. En bas, le même avec les variables de `LockHSBad`. Sous les flèches, le nom de chaque pas. L'espace vide du haut laisse la place des deux états ajoutés en bas. `top` est la valeur de `s` hors insertion ; 2 et 1 abrègent les enregistrements par leur champ `val`.*

La valeur initiale de `h_turn` est 1. Le premier pas inséré lui donne de nouveau la valeur 1, puisque le processus 2 laisse la priorité à l'autre. La condition `h_turn = 2` est donc fausse à l'état `l2`, et le processus 2 ne rend jamais le verrou. La dernière colonne du haut n'a pas d'équivalent en bas : la variable auxiliaire interdit un comportement de `Lock`.

Pourtant, tlapm prouve, avec chaque analyseur, les 279 obligations de la variante, comme celles de `LockHS`. Ce n'est pas une erreur de tlapm. Une condition de plus rend `SpecHS` plus forte, et les deux implications restent vraies. Elles ne parlent pas des comportements perdus.

TLC, avec le modèle publié, ne détecte le défaut que dans certains cas. Avec ses réglages par défaut, il signale un blocage : le processus 2 est arrêté en `l2` pendant que le processus 1 attend en `l1`. Sans la recherche des blocages, il ne trouve rien, et le nombre d'états distincts est le même que pour `LockHS`, 28.

Une autre variante ne produit aucun blocage. Le processus 2 ne peut y demander le verrou que si le processus 1 est le dernier à l'avoir pris. TLC l'accepte sans erreur, avec ou sans la recherche des blocages, alors qu'elle interdit aussi des comportements. Seul le nombre d'états distincts, 23 au lieu de 28, la signale à qui connaît la valeur attendue (`code/exemples_publies/tlc_variantes.sh`). Nous n'avons pas soumis cette seconde variante à tlapm.

TLC établit le défaut de `LockHSBad` lorsque la propriété vérifiée porte sur le pas perdu, celui où le processus 2 rend le verrou. Deux modèles du dossier emploient cette propriété. `LockTLC` trouve un comportement de `Lock` où ce pas a lieu. `LockHSBadTLC` vérifie qu'il n'a lieu dans aucun comportement de la variante.

#### 7.6.3 Le théorème `Harmless` : le verrou et `LockHS` permettent les mêmes comportements

Avec `\EE`, la condition manquante devient une formule. Dans un module qui étend `Lock`, l'instance `HS(h_turn, s)` désigne `LockHS` avec ses deux variables en paramètres :

```tla
HS(h_turn, s) == INSTANCE LockHS
...
THEOREM Harmless == Spec <=> \EE h_turn, s : HS(h_turn, s)!SpecHS
```

De droite à gauche, c'est le théorème publié `SpecHS => Spec`, suivi d'une élimination. De gauche à droite, c'est l'affirmation qui manquait : pour tout comportement du verrou, on peut répéter des états et trouver des valeurs de `h_turn` et de `s` qui conviennent (section 2.3). Les répétitions sont nécessaires ici, puisque `s` ajoute deux pas après chaque prise. Le théorème `AjoutHistorique` de la section 4.4 a la même forme.

**Les variables de la preuve.** `SpecHS` n'a pas la forme des formules de la bibliothèque : son `s` est un enregistrement, alors qu'un compteur est un nombre. La preuve prend donc dans la bibliothèque un compteur `k` et un historique `h`, dont l'existence est un théorème, puis elle en déduit les deux variables publiées :

```tla
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 0,
       Count     <- LAMBDA u, w : IF u[2] = 1 /\ w[2] = 0 THEN 2 ELSE 0
...
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : 1,
       Update <- LAMBDA u, w, h : IF u[3] = 2 /\ w[3] = 1 THEN Other(Owner(w[1])) ELSE h
...
sBar(k) == IF k = 0 THEN Top
                    ELSE [id |-> "l1", ctxt |-> Owner(pc), val |-> k]
```

Le compteur observe `<<pc, lock>>`. `Count` demande deux pas quand `lock` passe de 1 à 0, donc après chaque prise. L'historique observe `<<pc, lock, k>>`, car `h_turn` change pendant le premier pas inséré, quand `k` passe de 2 à 1. `Owner` donne le processus qui est dans la section critique, et `Top` a la même valeur que le `top` publié. `h` donne directement `h_turn`, et `sBar(k)` calcule l'enregistrement `s` à partir du nombre `k`. `EEIntro` accepte ce témoin.

**Le lemme et le théorème.** Le lemme `Mapping` contient l'essentiel du travail. Il dit que `Spec`, la formule du compteur `k` et celle de l'historique `h` impliquent `HS(h, sBar(k))!SpecHS`. C'est un raffinement ordinaire, sans `\EE`. La fin de la preuve suit la forme générale de la section 7.3. `<1>1` y suppose `Spec`, `<2>1` introduit `k` et `<2>3` introduit `h` :

```tla
  <2>4. HS(h, sBar(k))!SpecHS  BY <1>1, <2>1, <2>3, Mapping, PTL
  <2>. QED  BY <2>4, EEIntro
```

**Le contrôle par la variante fausse.** Nous avons repris cette preuve pour `LockHSBad`, en séparant les pas `l0`, `cs` et `l2`. Une seule obligation sur 121 échoue, celle du pas `l2` (`code/exemples_publies/NegHarmless.tla`). Dans le dépôt, le théorème faux `BadRelease` du module `NegLockHS` reprend ce seul pas, et tlapm le refuse. L'échec de la preuve se produit donc à l'endroit exact du défaut, que les théorèmes publiés ne voyaient pas.

**La conséquence pour Peterson.** `Harmless` montre que l'ajout publié était correct. Il en résulte un énoncé sur le verrou lui-même, `Spec => \EE h_turn, s : HS(h_turn, s)!PSpec`, où `PSpec` est la formule `P!Spec` de `LockHS`. Cet énoncé dit bien quelque chose du verrou : `PSpec` calcule l'état de Peterson à partir de `pc`, `h_turn` et `s`, et `pc` n'est pas cachée.

**Une équivalence plus forte, le coût et les limites.** `Harmless` ne dit pas que `Lock` et `Peterson` sont équivalents. tlapm prouve aussi cette équivalence, et la preuve demande une prophétie. Près d'un tiers des lignes de nos deux modules répète des preuves publiées. L'exemple porte sur deux processus et sur la sûreté : ses spécifications n'ont pas de condition d'équité. L'annexe G.13 donne les détails.

**Conséquence pratique.** Un théorème qui part d'une spécification déjà enrichie, comme `SpecHS => P!Spec`, ne donne que la moitié de l'argument. L'autre moitié est une formule `Spec => \EE ...`, et il faut la prouver.

**Conséquence pratique du chapitre 7.** Les variables auxiliaires ajoutent peu de texte. Dans `QuizRefine`, les lemmes d'existence demandent quatorze lignes et le théorème dix-sept. Le travail reste dans l'invariant et dans la traduction des pas, comme pour un raffinement sans `\EE`. En échange, le théorème final parle de la réalisation elle-même.

## Modules de cette partie

Le tableau 8 donne, pour chaque module de la partie I, son contenu et le nombre d'obligations prouvées.

| Module | Contenu | Chapitre | Obligations prouvées |
|---|---|---|---|
| `VraiFaux` | les huit formules | 2 | 113 |
| `SeuilRefine` | refinement mapping seul | 3 | 17 |
| `Refus` | deux étapes refusées à dessein | 3 | 26 sur 28 |
| `TemoinVariable` | le témoin d'une variable primée dans `ENABLED` ; un refus à dessein | 3 | 5 sur 6 |
| `SeuilEquite` | témoin expression, avec équité | 3 | 32 |
| `MemoireRefine` | historique | 4 | 24 |
| `MemoireEquite` | témoin variable, avec équité | 3, 4 | 32 |
| `AnnonceRefine` | prophétie | 5 | 35 |
| `PretRefine` | bégaiement | 6 | 29 |
| `NegVariantes` | quatre théorèmes faux, refusés | 4 à 6 | 0 sur 4 |
| `AjoutSansDanger` | l'ajout est une équivalence | 4 à 6 | 48 |
| `QuizRefine` | les trois variables ; copie du dépôt | 7 | 54 |
| `NegQuiz` | trois théorèmes faux, refusés ; copie du dépôt | 7 | 0 sur 3 |
| `Canevas` | la forme générale | 7 | 24 |
| `QuizProps` | propriété transférée | 7 | 24 |

*Tableau 8. Résultats d'exécution, identiques avec les deux analyseurs. Le compte inclut les obligations triviales. Le script `code/run.sh` rejoue un module.*

Les modules de la section 7.6 n'y figurent pas. Ils sont dans le dossier `8_published_locks` des exemples, avec un `README.md`, et leurs contre-exemples dans `negative_controls`.

Les durées dépendent de la charge de la machine et ne donnent qu'un ordre de grandeur. Sur une machine à quatre cœurs partagée avec d'autres calculs, `QuizRefine` demande une seconde, et le plus long des modules prouvés que nous avons mesurés, `SeuilEquite`, six secondes. Les modules de refus sont plus longs, trente-six secondes pour `NegQuiz`, parce que les prouveurs vont au bout de leur délai.

Les références abrégées renvoient aux textes suivants. [TLA] : L. Lamport, *The Temporal Logic of Actions*, prépublication de novembre 1993, dont nous citons la pagination ; article paru dans ACM TOPLAS en 1994. *Specifying Systems* : L. Lamport, Addison-Wesley, 2002. *Auxiliary Variables in TLA+* : prépublication arXiv:1703.05121, 2017, dont la section 9.6 donne les auteurs.
