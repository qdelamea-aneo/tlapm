# Partie II. Sur quoi repose la confiance dans les règles

La partie I cite trois règles dans ses preuves : `EEIntro`, `EEElim` et `AAElim`. La bibliothèque en emploie trois autres : `AAIntro`, `EETrace` et `EEInsert`. Ces six principes sont tout ce que tlapm admet sur `\EE` et `\AA`. Le reste, dont l'historique, la prophétie et le bégaiement, est prouvé à partir d'eux.

Le chapitre 8 présente cette réduction, et le chapitre 9 les raisons pour lesquelles les six principes sont vrais. Les arguments sont donnés ici en français et avec des dessins ; les preuves formelles en Isabelle font l'objet de la partie IV.

## 8. Six principes suffisent, et la bibliothèque est prouvée à partir d'eux

Une règle fausse suffit à rendre fausses toutes les preuves qui l'emploient. Ce chapitre explique comment le nombre de règles a été réduit, puis présente les deux formules TRACE et INSERT. Il montre ensuite comment l'historique devient un théorème, d'abord sur le quiz, puis en général. Il termine par la carte de la bibliothèque.

### 8.1 Réduire le nombre de règles réduit ce qu'il faut admettre

Quand une étape cite un théorème, tlapm a vérifié la preuve de ce théorème. Quand une étape cite un pragma, tlapm exécute un programme qui répond oui ou non. Si ce programme se trompe, un énoncé faux passe pour prouvé, et aucune autre vérification ne le détecte. Chaque pragma doit donc être justifié en dehors de TLA+.

Il serait naturel d'avoir un pragma pour l'historique et un autre pour la prophétie. La première version de nos règles, écrite à la main, procédait ainsi. Chacun de ces pragmas acceptait une famille infinie de formules, celles qui « ont la forme d'un historique » ou « d'une prophétie ». Il fallait un programme pour reconnaître chaque forme et un argument de correction par forme. Or un prime mal placé, ou un ensemble qui dépend d'une variable, suffit à rendre la formule fausse.

Dans la version décrite, deux pragmas remplacent ceux-là, `EETrace` et `EEInsert`. Chacun accepte *une seule formule*, écrite une fois pour toutes. Le tableau 9 résume la différence.

| | Première version des règles | Version décrite |
|---|---|---|
| Règles logiques | `EEIntro`, `EEElim`, `AAIntro`, `AAElim` | les mêmes |
| Règles pour les variables auxiliaires | des familles de formules | deux formules, TRACE et INSERT |
| Historique, prophétie, bégaiement | admis par une règle, ou absents | théorèmes prouvés par tlapm |
| Ajouter une nouvelle construction | une nouvelle règle à justifier | un nouveau théorème à prouver |

*Tableau 9. Ce qui est admis et ce qui est prouvé.*

La dernière ligne a déjà servi : les tableaux de prédictions et l'insertion d'un pas par élément d'un ensemble ont été ajoutés sans modifier l'outil.

### 8.2 TRACE : un tableau contient toutes les valeurs successives d'une variable

La première formule s'énonce ainsi : *le long de tout comportement, il existe un compteur et un tableau qui contiennent toute l'histoire de `v`*. Le module `AuxKernel` l'écrit :

```tla
Trace(v, c, t) == /\ c = 0
                  /\ [][v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
                  /\ [](v = t[c])

THEOREM TraceExists == \AA v : \EE c, t : Trace(v, c, t)
```

- `c` compte les changements de `v`. Il vaut 0 au début et augmente de 1 à chaque changement.
- `t` est une fonction, la même dans tous les états. L'écriture `\EE t`, plutôt que `\E t`, permet de nommer `c` et `t` par une seule élimination.
- La troisième ligne relie les deux : la valeur courante de `v` est `t[c]`. Donc `t[n]` est la valeur de `v` après son `n`-ième changement.

La figure 14 présente la formule sur un comportement où `x` vaut 0, 1, 1, 0, 5.

![Figure 14. TRACE](fig/fig14-trace.svg)

*Figure 14. Le compteur `c` est la position courante dans le tableau `t`. Le bas de la figure décrit l'état encadré.*

Dans l'état 3, `c` vaut 2. Les cases `t[0]` et `t[1]` contiennent le passé, et les cases à partir de `t[3]` contiennent le futur. Les points d'interrogation sont les valeurs que le dessin ne montre pas. Si `x` ne change que `n` fois en tout, les cases à partir de `t[n+1]` ne sont jamais lues, et la formule ne dit rien à leur sujet.

TRACE donne donc le passé *et* le futur, sous une forme que l'on manipule avec une fonction, un entier et l'arithmétique. L'historique lit le tableau vers la gauche, la prophétie vers la droite. La formule 5 du chapitre 2, `\EE x : [][y' = x]_y`, se prouve ainsi avec le témoin `t[c + 1]`, où `t` est le tableau de `y`.

### 8.3 INSERT : un nombre choisi de copies suit chaque état

TRACE n'ajoute aucun pas. Le second principe s'en charge : *on peut insérer, après chaque état, le nombre de copies que l'on veut, et les compter*.

```tla
Insert(v, k, s) == /\ s = k
                   /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                   /\ []<><<s = 0>>_s

THEOREM InsertExists == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
```

- `k` est le nombre de copies demandé. Il peut varier d'un état à l'autre.
- `s` compte les copies qui restent. Tant que `s` n'est pas nul, `v` ne change pas.
- Quand `s` vaut 0, un pas du comportement de départ a lieu, et `s` prend la nouvelle valeur de `k`.
- La dernière ligne dit que le décompte se termine et recommence indéfiniment.

La figure 15 présente un exemple où trois états demandent 1, 3 et 1 copies.

![Figure 15. INSERT](fig/fig15-insert.svg)

*Figure 15. L'état `b` demande trois copies ; `s` y prend les valeurs 3, 2, 1 et 0.*

La prémisse demande au moins une copie. Si `k` valait toujours 0, `s` resterait à 0 et ne changerait jamais, ce que la troisième conjonction interdit. Sans la prémisse, le théorème serait donc faux, et l'admettre rendrait la logique contradictoire. Le théorème Isabelle `INSERT_without_premise_contradictory` l'établit.

La formule `After` du chapitre 6 demandait seulement `[]<>(s = 0)`, et permettait zéro copie. INSERT demande davantage : `s` change indéfiniment, même si `v` s'arrête. L'horloge de la bibliothèque a besoin de cette propriété (section 8.6).

### 8.4 L'historique devient un théorème : l'idée sur le quiz

Le théorème de l'historique affirme l'existence de `h`. Avec TRACE, il suffit de donner un témoin. Pour le quiz, l'ensemble des nombres affichés est l'ensemble des valeurs déjà lues dans le tableau, sauf 0 :

```tla
Vus(t, c) == {t[n] : n \in 0..c} \ {0}
```

Cette expression est une fonction de l'état, puisque `t` et `c` sont des variables. Le module `TraceQuiz` prouve avec elle que `QuizLow` réalise `QuizMemoire`, sans utiliser `AuxHistory` :

```tla
<1>2. \EE c, t : Trace(x, c, t)  BY TraceExists, AAElim
<1>3. SUFFICES ASSUME NEW VARIABLE c, NEW VARIABLE t, Trace(x, c, t)
               PROVE  \EE shown : Mem(shown)!Spec
  BY <1>2, EEElim
<1>4. Mem(Vus(t, c))!Spec  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
```

L'étape centrale du lemme `Refinement` est un calcul d'ensembles. Quand `c` augmente de 1, l'intervalle `0..c` gagne un élément, et `Vus(t, c)` gagne la nouvelle valeur de `x`, si elle n'est pas nulle.

### 8.5 Le témoin de l'historique est la case `c` d'une suite récurrente

La preuve générale suit la même idée. Mais la valeur de `h` n'est plus un ensemble que l'on peut décrire directement : elle est définie par récurrence à partir de `Init` et de `Update`. Voici le module `AuxHistory_proofs`, par morceaux.

**La suite des valeurs de `h`.** Pour un tableau `t` donné, `Val(t)` est la fonction dont la case `n` contient la valeur de l'historique après `n` changements.

```tla
Val(t) == CHOOSE f : f = [n \in Nat |->
                            IF n = 0 THEN Init(t[0]) ELSE Update(t[n-1], t[n], f[n-1])]

LEMMA ValDef == \A t : /\ Val(t)[0] = Init(t[0])
                       /\ \A n \in Nat : Val(t)[n+1] = Update(t[n], t[n+1], Val(t)[n])
```

Ce lemme ne contient aucun opérateur temporel. Sa preuve, de 14 lignes, applique le théorème `NatInductiveDef` de la bibliothèque standard de TLAPS, qui justifie les définitions par récurrence sur les entiers.

**Le témoin.** La valeur courante de l'historique est la case `c` de cette fonction.

```tla
LEMMA HistoryOf == ASSUME NEW VARIABLE v PROVE \EE h : History(v, h)
<1>1. \EE c, t : Trace(v, c, t)  BY TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(v, c, t) => \EE h : History(v, h)
  <2>. DEFINE h == Val(t)[c]
              A == [v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
```

**La vérification.** C'est encore un raffinement ordinaire, entre `Trace(v, c, t)` et `History(v, h)`. Le tableau 10 en lit les étapes.

```tla
  <2>1. c = 0 => c \in Nat  OBVIOUS
  <2>2. c = 0 /\ v = t[c] => HistoryInit(v, h)  BY ValDef DEF HistoryInit
  <2>3. c \in Nat /\ A => (c \in Nat)'  OBVIOUS
  <2>4. c \in Nat /\ A /\ v = t[c] /\ (v = t[c])' => [HistoryNext(v, h)]_<<h, v>>
    BY ValDef DEF HistoryNext
  <2>5. Trace(v, c, t) => History(v, h)
    BY <2>1, <2>2, <2>3, <2>4, PTL DEF Trace, History
  <2>. QED BY <2>5, EEIntro
<1>. QED BY <1>1, <1>2, EEElim
```

| Étape | Lecture |
|---|---|
| `<2>1`, `<2>3` | `c` est toujours un entier naturel. |
| `<2>2` | Au début, `h` vaut `Val(t)[0]`, donc `Init(v)`. |
| `<2>4` | Si `v` change, `c` augmente de 1 et `h` passe à la case suivante de `Val(t)`, donc à `Update(v, v', h)`. Sinon, rien ne change. |
| `<2>5` | `PTL` assemble ces faits. |
| `QED` | Introduction avec le témoin `Val(t)[c]`, puis élimination de `c` et de `t`. |

*Tableau 10. La vérification du témoin.*

**La généralisation.** La règle `AAIntro` transforme un énoncé prouvé pour une variable quelconque en un énoncé avec `\AA` :

```tla
THEOREM HistoryExists_proved == \AA v : \EE h : History(v, h)
BY HistoryOf, AAIntro
```

La forme `\AA v` a un intérêt pratique. `AAElim` permet ensuite de remplacer `v` par n'importe quelle fonction d'état, en particulier par un tuple de variables. Un seul théorème couvre ainsi tous les cas.

### 8.6 La même méthode donne toute la bibliothèque

La figure 16 présente les dépendances entre les modules.

![Figure 16. Dépendances de la bibliothèque](fig/fig16-bibliotheque.svg)

*Figure 16. Tout descend des deux formules TRACE et INSERT, énoncées dans `AuxKernel`.*

**Prophétie.** Le témoin est lu à droite de `c` dans le tableau. On cherche le premier pas à venir qui utilise la prédiction, et l'on choisit une valeur de `Values` qui s'accorde avec lui. S'il n'y en a pas, on choisit un élément quelconque de `Values`. `AuxProphecyArray` fait ce choix pour chaque indice, et `AuxProphecy` est le cas d'un seul indice.

**Bégaiement.** Deux différences séparent INSERT du théorème cherché. INSERT donne au moins une copie, alors que l'on peut en vouloir zéro. INSERT redémarre aussi son compteur après *tous* les pas de départ, même ceux qui ne changent pas `x`. La figure 17 présente la correction, faite dans `AuxInsert`. On demande à INSERT une copie de plus que le nombre voulu, puis on calcule un second compteur `q`, qui est un historique du couple `<<x, s>>`.

![Figure 17. Du compteur d'INSERT au compteur voulu](fig/fig17-compteur.svg)

*Figure 17. Le nombre voulu est 1 après un passage à 0, et 0 sinon, comme dans le quiz. `q` suit `s` avec un retard d'une unité, et reste à 0 quand `s` repart sans changement de `x`.*

`AuxStuttering` se déduit d'`AuxInsert`, et `AuxStutterSet`, qui insère un pas par élément d'un ensemble, se déduit d'`AuxStuttering` et d'un historique.

**Horloge.** `AuxClock` applique INSERT avec `k = 1`. La formule `s = 0` est alors alternativement vraie et fausse, sans fin.

Chaque théorème a deux exemplaires : l'énoncé, dans `AuxHistory.tla` par exemple, que l'on instancie, et la preuve, dans `AuxHistory_proofs.tla`. C'est l'organisation habituelle de la bibliothèque standard. tlapm ne vérifie pas que les deux énoncés coïncident ; le script `test/TOOLS/check_library_statements.py` du dépôt le fait.

**Conséquence pratique.** Pour croire à une preuve qui utilise l'historique, la prophétie ou le bégaiement, il suffit de croire aux six principes, au script de comparaison ci-dessus et à la partie ordinaire de tlapm. Une construction qui manque à la bibliothèque peut être prouvée par l'utilisateur, sans modifier l'outil.

## 9. Les six principes sont vrais pour la définition (49)

Les six principes sont la seule chose que l'on admette sur `\EE`. Ce chapitre donne pour chacun un argument tiré de la définition, puis la précaution que cet argument impose à l'outil. L'annexe G contient les démonstrations détaillées. Chaque principe est aussi un théorème d'Isabelle, prouvé à partir de la même définition et nommé entre parenthèses. La dernière section compare ces principes aux textes de Lamport et d'Abadi.

Dans tout le chapitre, σ désigne le comportement dont on parle. Rappelons que σ satisfait `\EE x : F` si l'on peut passer de σ à ρ en ajoutant ou en enlevant des répétitions, puis de ρ à τ en changeant les valeurs de `x`, de façon que τ satisfasse `F`.

### 9.1 Introduction : le témoin remplit la ligne cachée

*Principe.* Si `F(t)` est vraie, où `t` est une fonction d'état, alors `\EE x : F(x)` est vraie. (`EE_intro`)

*Argument.* La figure 5 du chapitre 3 contient toute l'idée. Prenons ρ égal à σ. Dans chaque état, calculons la valeur de `t` et écrivons-la dans la ligne `x` : nous obtenons τ. Dans τ, `x` vaut partout ce que `t` vaut dans σ. Dire `F(x)` de τ, c'est donc dire `F(t)` de σ, ce qui est vrai par hypothèse.

*Précaution.* Cet argument suppose que remplacer `x` par `t` dans le *texte* de la formule a l'effet attendu sur son *sens*. C'est exact pour les variables, les primes, `[]` et les connecteurs : `x'` devient `t'`, la valeur de `t` dans l'état suivant. C'est inexact dans `ENABLED`, qui parle d'états absents du comportement. Dans un tel état, `x` peut avoir une valeur quelconque, alors que `t` est contrainte par les autres variables. C'est l'origine de la condition de la section 3.4. La seconde forme d'`EEIntro` n'effectue aucun remplacement dans `ENABLED` et n'a donc pas ce défaut.

### 9.2 Élimination : la conclusion revient à σ si elle ne dépend ni de `x` ni des répétitions

*Principe.* Supposons que `C` et `F(x)` impliquent `G`, pour toute variable `x`. Supposons que `C` et `G` ne contiennent pas `x` et soient insensibles au bégaiement. Alors `C` et `\EE x : F(x)` impliquent `G`. (`EE_elim`)

*Argument.* Suivons la figure 6 du chapitre 3. Soit σ un comportement qui satisfait `C` et `\EE x : F(x)`. La définition donne ρ et τ, où τ satisfait `F(x)`.

1. `C` est vraie de σ. Elle est insensible au bégaiement, donc vraie de ρ. Elle ne contient pas `x`, donc vraie de τ.
2. `C` et `F(x)` sont vraies de τ. L'hypothèse du principe s'applique à τ, et donne `G` pour τ.
3. `G` ne contient pas `x`, donc elle est vraie de ρ. Elle est insensible au bégaiement, donc vraie de σ.

Il y a donc quatre conditions, deux sur `C` et deux sur `G`, et chacune sert une fois. Le raisonnement ne demande rien à `F`. tlapm exige pourtant que `F` soit, elle aussi, insensible au bégaiement. Sans cela, `\EE x : F` pourrait dépendre des valeurs de `x` dans σ, et `x` ne serait pas vraiment cachée (`EE_action_depends_on_hidden`).

*Précaution.* L'argument 2 applique l'implication à τ, qui n'est pas le comportement de départ. Il faut donc savoir ce qui, dans le contexte d'une étape, vaut aussi pour τ. La réponse tient en une phrase, que la suite du rapport reprendra souvent :

> **Un fait prouvé est vrai de tout comportement qui satisfait les hypothèses du contexte. Une hypothèse n'est connue que pour σ.**

Un lemme ou une étape antérieure est un fait prouvé. Il s'applique à τ, à condition que les hypothèses du contexte soient vraies de τ, ce qu'établit l'argument 1. C'est pourquoi les conditions portent sur toutes les hypothèses, même celles que l'étape ne cite pas : un fait cité peut en dépendre. tlapm doit donc savoir, pour chaque fait du contexte, s'il est prouvé ou supposé (section 10.3).

### 9.3 `\AA` : les deux principes précédents, par dualité

*Introduction.* Si `C` implique `F(x)` pour toute variable `x`, et si `C` ne contient pas `x` et est insensible au bégaiement, alors `C` implique `\AA x : F(x)`. (`AA_intro`)

*Élimination.* Si `\AA x : F(x)` est vraie, alors `F(t)` est vraie pour toute fonction d'état `t`. (`AA_elim`)

*Argument.* `\AA x : F` est défini comme `~ \EE x : ~F`. Pour l'introduction, supposons `C` vraie et `\AA x : F(x)` fausse. Alors `\EE x : ~F(x)` est vraie. Or `C` et `~F(x)` se contredisent, et l'élimination de la section 9.2, avec le but `FALSE`, conclut. Pour l'élimination de `\AA`, supposons `F(t)` fausse. Alors `~F(t)` est vraie, et l'introduction donne `\EE x : ~F(x)`, ce qui contredit l'hypothèse.

Les conditions sont donc les mêmes : celles de l'élimination de `\EE` pour `AAIntro`, celles de l'introduction de `\EE` pour `AAElim`.

### 9.4 TRACE : le comportement donné contient déjà le tableau

*Principe.* `\AA v : \EE c, t : Trace(v, c, t)`. (`TRACE`)

*Argument.* Soit σ un comportement, comme celui de la figure 14. Dans la ligne `c`, écrivons combien de fois `v` a déjà changé. Construisons un tableau dont la case `n` contient la valeur de `v` après son `n`-ième changement, et une valeur quelconque si `v` change moins de `n` fois. Écrivons ce même tableau dans la ligne `t` de tous les états. Les trois conjonctions de `Trace` sont alors vraies par construction, et aucun état n'a été ajouté.

*Précaution.* Le tableau doit être une *valeur* de TLA+, puisque l'on écrit `t` dans un état. Toute suite infinie de valeurs doit donc être une valeur. C'est le cas en TLA+, où une telle suite est une fonction de domaine `Nat`. Dans la preuve en Isabelle, c'est une hypothèse sur l'ensemble des valeurs ; la section 16.2 la discute.

### 9.5 INSERT : dédoubler des états ne change aucune formule insensible au bégaiement

*Principe.* `\AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)`. (`INSERT`)

*Argument.* Soit σ un comportement où `k` est toujours un entier non nul, comme dans la figure 15. Remplaçons chaque état par cet état suivi de `k` copies. Le résultat ρ est égal à σ au bégaiement près, car chaque état n'est répété qu'un nombre fini de fois. Dans la ligne `s`, écrivons le nombre de copies qui restent. Les deux premières conjonctions d'`Insert` sont vraies par construction. La troisième l'est parce que chaque groupe de copies est fini et contient au moins une copie.

*Précaution.* C'est le seul des six principes qui utilise la liberté d'ajouter des états. Avec la définition naïve du chapitre 2, les cinq autres resteraient vrais, et INSERT serait faux. INSERT ne peut donc pas être prouvé à partir des cinq autres. L'annexe G.11 donne cet argument, qui n'a pas été vérifié par une machine.

### 9.6 Les textes publiés justifient l'idée ; les énoncés avec `\EE` et la vérification manquaient

Le tableau 11 présente les résultats publiés sur lesquels ce travail s'appuie.

| Texte | Résultat | Ce qu'il ne donne pas |
|---|---|---|
| Lamport, *The Temporal Logic of Actions*, équation (49) et figure 9 | La définition de `\EE` ; la règle E1 (introduction avec une fonction d'état) et la règle E2 (élimination, si `x` n'est pas dans la conclusion), déclarées correctes | L'existence d'une variable auxiliaire ; les conditions sur un contexte de preuve qui contient des actions |
| Abadi et Lamport, *The Existence of Refinement Mappings*, propositions 4 et 5 | L'ajout d'une variable d'historique, puis de prophétie, conserve ce qui est visible ; démonstrations sur papier | Un énoncé avec `\EE` ; des prophéties en nombre infini par état |
| Même article, théorème 2 (complétude) | Sous trois hypothèses, si une réalisation est correcte, un historique et une prophétie suffisent pour obtenir un refinement mapping | Une méthode pour les trouver ; le cas où les hypothèses manquent |
| Lamport et Merz, *Auxiliary Variables in TLA+* | Les trois sortes de variables, dans la forme utilisée ici, avec de nombreux exemples | Les preuves de validité, annoncées pour un article futur (p. 3) |
| Lamport et Merz, *Prophecy Made Simple*, section 7 | Une esquisse de complétude avec une constante qui prédit le comportement entier | Une preuve vérifiée |

*Tableau 11. Statut : lu dans les textes cités.*

**E1 et E2.** Dans TLA, une formule générale est insensible au bégaiement par construction, car une action seule n'est pas une formule. La règle E2 n'a donc pas besoin de la condition de la section 3.3. Dans TLAPS, en revanche, le contexte d'une étape peut contenir `x' = x + 1`, et la condition devient indispensable. Quant à E1, Lamport signale lui-même que la substitution dans `ENABLED` demande un soin particulier [TLA, p. 38].

**Propositions 4 et 5.** Elles justifient la même intuition que nos théorèmes, mais pour des machines à états. Elles ne parlent pas de formules. La prophétie y est construite à rebours, d'un état vers le précédent. Cette construction exige qu'à chaque état corresponde un nombre *fini* de prédictions. Nos prophéties se lisent dans le comportement complet, donné par TRACE, et n'ont pas cette limite : `Values` peut être infini, comme `Nat \ {0}` dans le quiz.

**Théorème de complétude.** Il explique pourquoi l'historique et la prophétie reviennent dans tous les exemples. L'une de ses hypothèses demande qu'un début fini du comportement visible n'admette qu'un nombre fini de valeurs internes. Le quiz ne la satisfait pas, puisque `Choose` peut choisir une infinité de nombres. La preuve du chapitre 7 existe pourtant : ces hypothèses sont suffisantes, mais pas nécessaires. L'annexe G.12 les énonce.

**Ce que ce travail ajoute.** Trois points manquaient pour écrire un outil : les conditions exactes sur le contexte d'une étape, des énoncés d'existence avec `\EE` que l'on puisse citer, et une vérification mécanique des arguments. Les six principes et leur preuve en Isabelle répondent à ces trois points.

**Ce qui reste ouvert.** Aucune complétude n'est prouvée pour les six principes, et nous ne savons donc pas si tout raffinement vrai peut être prouvé avec eux. Un argument favorable existe. TRACE, appliqué au tuple de toutes les variables, donne le comportement entier au bégaiement près, et c'est l'ingrédient des esquisses de Lamport et Merz. Cet argument n'a été ni écrit en détail ni vérifié.

**Conséquence pratique.** Les six principes découlent de la définition publiée de `\EE`. Leur validité ne dépend ni du quiz ni de la bibliothèque. Il reste à contrôler que l'outil applique bien ces principes : c'est l'objet des parties III et IV.

## Modules et théorèmes de cette partie

Le tableau 12 indique où se trouve chaque résultat et ce qui l'établit.

| Élément | Emplacement | Statut |
|---|---|---|
| `TraceQuiz` | `code/` | prouvé par tlapm, 51 obligations, deux analyseurs |
| les huit modules `Aux*_proofs` | `library/` du dépôt | prouvés par tlapm, 396 obligations au total, dont 37 pour `AuxHistory_proofs`, deux analyseurs |
| `EE_intro`, `AA_elim` | `verified/temporal_quantifiers/Substitution.thy` | prouvés par Isabelle |
| `EE_elim`, `AA_intro` | `verified/temporal_quantifiers/Temporal_Quantifiers.thy` | prouvés par Isabelle |
| `TRACE`, `INSERT`, `TRACE_needs_sequences` | `verified/temporal_quantifiers/Kernel_Axioms.thy` | prouvés par Isabelle |
| INSERT ne dépend pas des cinq autres principes | annexe G.11 | argument sur papier |
| Complétude des six principes | | non établie |

*Tableau 12. Statut des résultats de la partie II.*
