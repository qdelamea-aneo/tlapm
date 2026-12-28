# Annexe B. Énoncé exact des six règles

Cette annexe est à consulter quand une étape est refusée, ou quand le tableau 2 ne suffit pas. Elle donne, pour chaque pragma, ce qu'il accepte et ce qu'il refuse. Elle suit le commentaire du module `library/TLAPS.tla`, qui est la référence.

## B.1 Conventions communes

**Ce que l'outil examine.** Le vérificateur reçoit l'obligation entière : le but, les faits utilisables, et aussi les hypothèses et les définitions masquées. Il accepte l'étape ou la refuse avec un message. Aucun autre prouveur n'est appelé. Un pragma de règle ne se combine pas avec un autre pragma dans le même `BY`.

**Fait utilisable.** C'est un fait cité dans le `BY`, ou un fait visible du contexte. Le but `A => G` peut se lire comme le but `G` avec les conjonctions de `A` comme faits utilisables supplémentaires. Le but `~F` se lit `F => FALSE`. De `A => C` et de `A`, les conjonctions de `C` deviennent utilisables.

**Fait prouvé et hypothèse.** Un *fait prouvé* est un théorème, une étape de la preuve en cours, ou l'étape `SUFFICES` que l'on justifie. Une *hypothèse* est tout le reste : l'`ASSUME` d'un théorème, d'une étape ou d'un `SUFFICES`, `HAVE`, `CASE`, `PICK`, le domaine d'une déclaration. tlapm fait lui-même cette distinction (section 10.3).

**Lemme avec variables.** Un fait prouvé

    ASSUME P, NEW VARIABLE x, H1, ..., Hn PROVE A => C

comporte trois éléments. La variable est `x`. Les hypothèses sont `H1`, ..., `Hn` et les conjonctions de `A`. La conclusion est `C`. L'hypothèse `P`, placée avant la variable, doit être un fait utilisable. Une *hypothèse latérale* est une hypothèse du lemme qui ne mentionne pas `x` et qui est un fait utilisable.

**Comparaison des formules.** Les formules sont comparées après dépliage de *toutes* les définitions, même non citées. Aucun `DEF` n'est donc nécessaire. Sont identifiés : les noms des variables liées, les deux écritures de la conjonction et de la disjonction (liste à puces ou `/\`), et l'orientation des égalités. Rien d'autre ne l'est : `[](A /\ B)` diffère de `[]A /\ []B`, et `<<x', y'>>` diffère de `<<x, y>>'`. Le dépliage est limité à trois millions de sous-expressions.

**Formule insensible au bégaiement.** C'est une formule construite à partir de prédicats d'état, de `[][A]_v`, `<><<A>>_v`, `WF_v(A)`, `SF_v(A)`, avec `[]`, `<>`, `~>`, `\EE`, `\AA`, les connecteurs, les quantificateurs et les autres opérateurs constants. Une action et un paramètre `TEMPORAL` ne le sont pas. Le corps de chaque `\EE` et de chaque `\AA` du but, et du fait éliminé, doit être insensible.

## B.2 `EEIntro` : prouver `\EE x : F`

Le but est `\EE x : F`, ou `P => \EE x : F`. Il y a deux formes.

**Première forme : le témoin est trouvé par comparaison.** Pour certaines fonctions d'état `t`, chaque conjonction de `F` avec `t` pour `x` est un fait utilisable.

```text
<1>1. Spec => H(<<x, y>>)
<1>2. Spec => \EE h : H(h)         BY <1>1, EEIntro
```

*Condition (section 3.4).* Si `F` contient `ENABLED A`, `WF_v(A)` ou `SF_v(A)`, et si `x` est primée dans `A`, alors `t` doit être une variable déclarée qui n'est pas primée dans `A`.

**Seconde forme : le témoin est nommé.** Un fait prouvé a pour conclusion `F`, et une hypothèse `[](x = t)` pour chaque variable liée `x`. Ses autres hypothèses sont latérales. Si `F` est `P => Q`, la conclusion peut être `Q`, et les conjonctions de `P` peuvent être des hypothèses.

```text
<1>1. ASSUME NEW VARIABLE h  PROVE  Spec /\ [](h = hbar) => HSpec(h)
<1>2. Spec => \EE h : HSpec(h)     BY <1>1, EEIntro
```

*Condition.* Dans les hypothèses du contexte aussi, le corps de chaque `\EE` et de chaque `\AA` doit être insensible au bégaiement.

*Précautions.* Toutes les variables liées doivent être déclarées dans le fait ; les deux formes ne se mélangent pas. Dans la preuve de `<1>1`, on écrit `(h = hbar)'` et non `h' = hbar'`, pour que PTL reconnaisse la formule.

## B.3 `EEElim` : utiliser `\EE x : F`

Le but est `G`. Il faut un fait utilisable `\EE x : F`, et un fait prouvé de conclusion `G` dont les hypothèses sont des conjonctions de `F` ou des hypothèses latérales.

```text
<1>1. \EE h : H(h)
<1>2. ASSUME NEW VARIABLE h  PROVE  H(h) => G
<1>3. G                            BY <1>1, <1>2, EEElim
```

ou

```text
<1>2. SUFFICES ASSUME NEW VARIABLE h, H(h)  PROVE G
      BY <1>1, EEElim
```

ou, en une étape, avec un lemme `L` qui prouve `H(h) => G` :

```text
THEOREM (\EE h : H(h)) => G        BY L, EEElim
```

*Conditions (section 3.3).* `G`, les antécédents du but et *toutes les hypothèses* en vigueur doivent être insensibles au bégaiement, même celles qui ne sont pas utilisables. Les faits prouvés peuvent avoir une forme quelconque.

## B.4 `AAIntro` : prouver `\AA x : F`

Il faut un fait prouvé de conclusion `F`, dont toutes les hypothèses sont latérales. Si `F` est `P => Q`, la conclusion peut être `Q`, et les conjonctions de `P` peuvent être des hypothèses. Les conditions sur le contexte sont celles d'`EEElim`.

```text
<1>1. ASSUME NEW VARIABLE b  PROVE  Cut(b) => P(b)
<1>2. \AA b : Cut(b) => P(b)       BY <1>1, AAIntro
```

## B.5 `AAElim` : utiliser `\AA x : F`

Il faut un fait utilisable `\AA x : F`. Le but est `F` avec une fonction d'état `t` pour `x`. La condition sur `t` est celle de la première forme d'`EEIntro`.

```text
<1>1. \AA b : P(b)
<1>2. P(<<v, w>>)                  BY <1>1, AAElim
```

## B.6 `EETrace` et `EEInsert` : deux formules closes

Chacun de ces pragmas accepte une seule formule. Un utilisateur ne les cite pas. Il emploie les théorèmes `TraceExists` et `InsertExists` du module `AuxKernel`, ou les modules qui en dérivent. Nous écrivons `c` le compteur de TRACE, comme au chapitre 8 ; le commentaire de `TLAPS.tla` l'écrit `h`.

```text
TRACE    \AA v : \EE c, t :
            /\ c = 0
            /\ [][v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
            /\ [](v = t[c])

INSERT   \AA v, k : [](k \in Nat \ {0}) => \EE s :
            /\ s = k
            /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
            /\ []<><<s = 0>>_s
```

## B.7 Ce que les règles refusent sans que ce soit faux

| Refus | Contournement |
|---|---|
| Un lemme avec une constante avant sa variable : `ASSUME NEW n, NEW VARIABLE h PROVE ...` | Reformuler le lemme en une étape pour la constante présente (`QuizProps`, étape `<1>1` du théorème `Haut`) |
| Une hypothèse `[](A /\ B)` quand le corps contient `[]A /\ []B` | Écrire le lemme avec `[]A` et `[]B` |
| Deux `\EE` à gauche : `(\EE h : F) /\ (\EE k : G) => R` | Éliminer l'un après l'autre |
| Des variables déclarées dans un autre ordre que celui du quantificateur | Respecter l'ordre |
| `\cdot` dans le but, ou dans une hypothèse en vigueur quand on emploie `EEElim` ou `AAIntro` | Reformuler ; un fait prouvé de cette sorte est ignoré |
| Un `ENABLED`, un `WF` ou un `SF` d'un module instancié, si un argument ou une expression substituée contient un prime | Citer avec `DEF` la définition qui le contient |
| Une nouvelle variable qui porte le nom d'une variable `NEW` déjà déclarée | Choisir un autre nom |

Une déclaration de tuple dans un `PICK` ou un `TAKE` ne donne pas un refus : tlapm s'arrête avec un message, avec ou sans règle de `\EE` (section 19.1). Il faut déclarer les composantes séparément. Une définition `RECURSIVE` arrête aussi tlapm, sans message clair ; il faut employer une fonction récursive.

## B.8 Ce que les règles ne contrôlent pas

- Une étape `OMITTED` est utilisée sans preuve, comme avec toute autre méthode (section F.4.3).
- L'option `-C`, qui fait relire des preuves par Isabelle, ne couvre pas ces étapes. Elle ne couvre pas non plus celles que prouvent PTL ou un prouveur SMT.
- Les règles supposent les niveaux tels que SANY les contrôle. L'analyseur par défaut accepte quelques modules que SANY refuse, par exemple quand `NEW c` masque une constante `c` du module. Le commentaire de `TLAPS.tla` cite un autre cas : une instance qui remplace une constante par une fonction d'état, dans un module qui contient des théorèmes temporels. La version décrite le refuse maintenant avec les deux analyseurs. L'option `--parser sany` écarte ces modules.

---

# Annexe C. Théorèmes de la bibliothèque et critère de choix

Cette annexe aide à choisir un module de `library/` et donne son théorème. Le début de la section 7.3 aide à reconnaître ce qui manque. Les formules déjà présentées dans la partie I ne sont pas répétées. Un module s'utilise en trois temps : on l'instancie avec des opérateurs constants, on cite son théorème avec `AAElim`, puis on nomme la variable avec `EEElim`. Pour les modules C.2 à C.7, l'en-tête contient un exemple complet, qui est aussi un module exécutable de `examples/temporal_quantifiers/1_first_steps`.

## C.1 Choisir un module

| Ce qui manque à la réalisation | Module | Condition à prouver |
|---|---|---|
| Une information sur le passé | `AuxHistory` | aucune |
| Un choix fait plus tard | `AuxProphecy` | chaque choix était prévisible |
| Plusieurs choix en attente à la fois | `AuxProphecyArray` | la même, par indice |
| Un nombre donné de pas | `AuxStuttering` | les nombres sont des naturels |
| Un pas par élément d'un ensemble | `AuxStutterSet` | les ensembles sont finis |
| Un mouvement qui ne s'arrête jamais | `AuxClock` | aucune |
| Un nombre de pas qui dépend de tout le comportement | `AuxInsert` | aucune |
| Une construction absente de cette liste | `AuxKernel` | selon le cas |

## C.2 `AuxHistory`

*On donne* `Init(u)` et `Update(u, w, h)`.

*Formule* `History(v, h)` : section 4.2.

```tla
THEOREM HistoryExists == \AA v : \EE h : History(v, h)
```

*Quand l'utiliser.* La variable cachée dépend de ce qui s'est passé. *Précaution.* `v` contient toutes les variables dont `Init` et `Update` ont besoin. Exemples : `MemoireRefine`, `MinMaxRefine`, `QueueLog`.

## C.3 `AuxProphecy`

*On donne* `Values`, `Uses(u, w)` et `Good(i, u, w)`.

*Formules* `Possible(v)` et `Prophecy(v, p)` : section 5.3.

```tla
THEOREM ProphecyExists == \AA v : Possible(v) => \EE p : Prophecy(v, p)
```

*Quand l'utiliser.* La spécification choisit avant la réalisation. *Précaution.* Une prédiction qui n'est jamais utilisée peut avoir n'importe quelle valeur de `Values`. Exemples : `AnnonceRefine`, `SendIntP`, `TicketRefine`.

## C.4 `AuxProphecyArray`

*On donne* `Index`, `Values`, `Uses(d, u, w)` et `Good(d, i, u, w)`. L'ensemble `Index` est constant et peut être infini.

```tla
PossibleInit    == Values # {}
PossibleNext(v) == \A d \in Index : Uses(d, v, v') => \E i \in Values : Good(d, i, v, v')
Possible(v)     == PossibleInit /\ [][PossibleNext(v)]_v

ProphecyInit(p)    == p \in [Index -> Values]
ProphecyNext(v, p) == /\ v' # v
                      /\ p' \in [Index -> Values]
                      /\ \A d \in Index : IF Uses(d, v, v') THEN Good(d, p[d], v, v')
                                                            ELSE p'[d] = p[d]
Prophecy(v, p)     == ProphecyInit(p) /\ [][ProphecyNext(v, p)]_<<p, v>>

THEOREM ProphecyExists == \AA v : Possible(v) => \EE p : Prophecy(v, p)
```

*Quand l'utiliser.* Un choix est en attente pour chaque message, chaque lecteur, etc. Exemples : `SendSetUndoRefine`, `SnapStep2`.

## C.5 `AuxStuttering`

*On donne* `InitCount(u)` et `Count(u, w)`.

```tla
CountableInit(x) == InitCount(x) \in Nat
CountableNext(x) == Count(x, x') \in Nat
Countable(x)     == CountableInit(x) /\ [][CountableNext(x)]_x
```

*Formule* `After(x, s)` : section 6.2.

```tla
THEOREM AfterExists == \AA x : Countable(x) => \EE s : After(x, s)
```

Le second théorème insère les pas *avant* un changement. Leur nombre `m` est alors une prédiction.

```tla
BeforeInit(s, m)    == m \in Nat /\ s = m
BeforeNext(x, s, m) == \/ s = 0 /\ x' # x /\ m = Count(x, x') /\ m' \in Nat /\ s' = m'
                       \/ s # 0 /\ x' = x /\ m' = m /\ s' = s - 1
Before(x, s, m)     == /\ BeforeInit(s, m)
                       /\ [][BeforeNext(x, s, m)]_<<s, m, x>>
                       /\ []<>(s = 0)

THEOREM BeforeExists == \AA x : [][CountableNext(x)]_x => \EE s, m : Before(x, s, m)
```

*Quand l'utiliser.* Un pas de la réalisation correspond à plusieurs pas de la spécification. *Précaution.* `x` est le tuple de toutes les variables de la réalisation et des variables auxiliaires déjà ajoutées ; seule une variable qui ne change jamais seule peut être omise. Exemples : `PretRefine`, `HourRefine`, `CoinRefine`.

## C.6 `AuxStutterSet`

*On donne* `InitTasks(u)` et `Tasks(u, w)`.

```tla
FiniteInit(x) == IsFiniteSet(InitTasks(x))
FiniteNext(x) == IsFiniteSet(Tasks(x, x'))
Finite(x)     == FiniteInit(x) /\ [][FiniteNext(x)]_x

StutterSetInit(x, q) == q = InitTasks(x)
StutterSetNext(x, q) == \/ q = {} /\ x' # x /\ q' = Tasks(x, x')
                        \/ x' = x /\ \E e \in q : q' = q \ {e}
StutterSet(x, q)     == /\ StutterSetInit(x, q)
                        /\ [][StutterSetNext(x, q)]_<<q, x>>
                        /\ []<>(q = {})

THEOREM StutterSetExists == \AA x : Finite(x) => \EE q : StutterSet(x, q)
```

*Quand l'utiliser.* Un pas de la réalisation termine plusieurs opérations de la spécification, une par élément d'un ensemble. L'ordre n'est pas précisé. Exemple : `SnapStep2`.

## C.7 `AuxClock`

```tla
ClockInit(t) == t = FALSE
ClockNext(t) == t' = ~t
Clock(t)     == ClockInit(t) /\ [][ClockNext(t)]_t /\ []<><<ClockNext(t)>>_t

THEOREM ClockExists == \EE t : Clock(t)

PaceNext(x, t) == t' = ~t /\ (t \/ x' = x)
Pace(x, t)     == ClockInit(t) /\ [][PaceNext(x, t)]_<<t, x>> /\ []<><<ClockNext(t)>>_t

THEOREM PaceExists == \AA x : \EE t : Pace(x, t)
```

*Quand l'utiliser.* Une variable cachée doit avancer indéfiniment, même quand la réalisation est arrêtée. `Pace` impose en plus au moins un pas inséré avant chaque changement de `x`. Exemples : `ClockCountdown`, `CounterMC`.

## C.8 `AuxInsert`

*On donne* `Count(t, n)`, le nombre de pas à insérer après le `n`-ième changement, où `t` est la suite de toutes les valeurs de `x`.

```tla
Number(t, n) == IF Count(t, n) \in Nat THEN Count(t, n) ELSE 0

StepsInit(t, s)    == s = Number(t, 0)
StepsNext(x, c, t, s) == \/ s = 0 /\ x' # x /\ s' = Number(t, c')
                         \/ s # 0 /\ x' = x /\ s' = s - 1
Steps(x, c, t, s)  == /\ Trace(x, c, t)          \* see module AuxKernel
                      /\ StepsInit(t, s)
                      /\ [][StepsNext(x, c, t, s)]_<<s, x>>
                      /\ [](s \in Nat)
                      /\ []<>(s = 0)

THEOREM StepsExist == \AA x : \EE c, t, s : Steps(x, c, t, s)
```

*Quand l'utiliser.* Le nombre de pas dépend de tout le passé ou de tout le futur. `AuxStuttering` suffit le plus souvent.

## C.9 `AuxKernel`

Ce module contient `TraceExists` et `InsertExists`, présentés aux sections 8.2 et 8.3 et énoncés en B.6. On ne l'utilise directement que pour prouver une nouvelle construction. `TraceQuiz` en est un exemple.

## C.10 Lois des quantificateurs

La monotonie, la distribution de `\EE` sur `\/`, l'échange de deux `\EE` ou le renommage ne sont pas des théorèmes de la bibliothèque. Un théorème de TLA+ ne peut pas porter sur une formule temporelle quelconque `F(x)`. Le module `QuantifierLaws` de `1_first_steps` contient la preuve de chacune de ces lois pour des formules particulières, à recopier.
