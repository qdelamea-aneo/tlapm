# Partie IV. La preuve formelle en Isabelle, sans prérequis

Le chapitre 9 a donné des arguments informels en faveur des six principes. Le chapitre 11 a montré un vérificateur engendré par Isabelle. Cette partie explique ce qui est prouvé exactement, et comment lire ces preuves quand on ne connaît que TLAPS.

Le chapitre 13 présente Isabelle. Le chapitre 14 lit la définition de `\EE` et l'énoncé de l'élimination. Le chapitre 15 explique ce que signifie « un programme prouvé ». Le chapitre 16 traite les deux hypothèses qui restent, puis assemble la chaîne complète, de l'étape écrite au théorème vrai. Les fichiers cités se trouvent dans `verified/temporal_quantifiers/`, sauf ceux du dossier `code/` de ce rapport.

## 13. Isabelle pour un utilisateur de TLAPS

Ce chapitre explique ce qui garantit un théorème d'Isabelle, donne les notations dont les suivants ont besoin, compare Isabelle à TLAPS, puis situe ce travail par rapport aux deux formalisations de TLA qui existaient.

### 13.1 Un petit noyau contrôle tous les théorèmes

Isabelle est un assistant de preuve développé depuis 1986, à Cambridge et à Munich. La logique que nous utilisons est HOL, la *logique d'ordre supérieur* (Higher-Order Logic). C'est une logique ordinaire, avec des connecteurs, des quantificateurs et des fonctions, dans laquelle toute expression a un type.

La figure 23 présente le trajet d'une preuve.

![Figure 23. Le noyau d'Isabelle](fig/fig23-noyau.svg)

*Figure 23. Une preuve dans Isabelle. `simp`, `blast`, `auto` et `metis` sont des programmes de recherche de preuves. Le contrôle final détecte les oracles ; les axiomes se cherchent dans le texte (section 13.2).*

Le *noyau* est la partie du programme qui définit le type des théorèmes. Il fournit quelques fonctions, une par règle de déduction. Le langage de programmation garantit que ces fonctions sont le seul moyen de construire un théorème.

Les automatismes sont des programmes volumineux, qui cherchent des preuves. Le noyau en exécute chaque déduction, et refuse une déduction incorrecte. C'est la même séparation entre recherche et contrôle qu'à la section 11.2.

Deux mécanismes permettent d'ajouter un énoncé sans preuve. Le premier est l'*axiome*. Le second est l'*oracle*, un programme externe dont le noyau accepte la réponse en gardant la trace de son nom. L'instruction `sorry`, qui remplace une preuve manquante, est un oracle.

### 13.2 Une théorie se lit comme un module TLA+

Une *théorie* est un fichier de définitions, d'énoncés et de preuves. Elle importe d'autres théories, comme un module en étend d'autres. Une *session* est un ensemble de théories vérifiées ensemble par la commande `isabelle build`.

Le tableau 16 donne les symboles employés dans la suite.

| Symbole | Lecture | En TLA+ |
|---|---|---|
| `∀` `∃` `∧` `∨` `¬` `⟶` `⟷` `∈` | logique ordinaire | `\A` `\E` `/\` `\/` `~` `=>` `<=>` `\in` |
| `λσ. e` | la fonction qui associe `e` à `σ` | `[σ \in ... \|-> e]` |
| `f a b` | la fonction `f` appliquée à `a` puis à `b` | `f[a][b]` |
| `e :: T` | `e` est de type `T` ; `A ⇒ B` est le type des fonctions de `A` vers `B` | |
| `⟹` | « implique », entre les hypothèses et la conclusion d'un énoncé | `ASSUME ... PROVE ...` |
| `⋀x. P` | « pour tout `x` », dans une hypothèse d'un énoncé | `ASSUME NEW x PROVE P` |
| `σ ⊨ F` | le comportement `σ` satisfait `F` | |
| `⊢ F` | `F` est vraie de tous les comportements | `THEOREM F` |
| `□F`, `∃∃x: F` | nos définitions de `[]F` et de `\EE x : F` | `[]F`, `\EE x : F` |

*Tableau 16. Les symboles d'Isabelle employés dans cette partie.*

L'extrait suivant vient de `code/partie4/isabelle/Premiers_Pas.thy`, écrit pour ce rapport.

```isabelle
definition never_changes :: "'x ⇒ ('x, 'v) formula"
  where "never_changes x = (λσ. ∀n. σ n x = σ 0 x)"

theorem five_seven:
  assumes "never_changes x σ"
  shows "σ 5 x = σ 7 x"
proof -
  have "σ 5 x = σ 0 x" using assms by (simp add: never_changes_def)
  moreover have "σ 7 x = σ 0 x" using assms by (simp add: never_changes_def)
  ultimately show ?thesis by simp
qed
```

La définition introduit une formule qui dit que `x` ne change jamais. `σ n x` y est la valeur de `x` dans l'état `n` du comportement `σ`. Dans le type, `'x` et `'v` sont des paramètres : le type des noms de variables et celui des valeurs.

La preuve a la structure d'une preuve TLAPS. `have` énonce une étape, `show ?thesis` est le `QED`, `using` cite des faits et `by` donne la méthode. L'expression `simp add: never_changes_def` demande la simplification avec cette définition, comme `BY DEF`. `assms` désigne les hypothèses de l'énoncé, et `proof -` ouvre une preuve par étapes. Les mots `moreover` et `ultimately` rassemblent les étapes pour la dernière.

Le même fichier contient un énoncé sans preuve, puis un théorème qui en dépend.

```isabelle
lemma not_proved: "σ 5 x = σ 7 x" sorry
theorem looks_proved: "σ 7 x = σ 5 x" by (rule not_proved[symmetric])
```

Isabelle n'accepte les deux que dans un mode de travail provisoire, et garde la trace de l'énoncé non prouvé. Voici la réponse, obtenue à l'exécution.

```text
five_seven: 0 oracle(s); looks_proved: 1 oracle(s)
```

La trace suit donc `sorry` à travers tous les théorèmes qui l'utilisent. Un contrôle final de nos théories échoue si l'un des théorèmes principaux dépend d'un oracle.

Un axiome ne laisse pas cette trace. Il faut le chercher dans les fichiers, sous le mot `axiomatization`. Le script `check.sh`, qui lance la vérification des théories, fait d'abord cette recherche, et s'arrête s'il trouve un axiome ou une preuve inachevée (section D.3.1). Des quatre sessions de ce travail (section 16.3), les trois premières ne contiennent aucun axiome. La quatrième importe ceux de la théorie des ensembles (section 16.2).

### 13.3 Isabelle rejoue chaque preuve ; TLAPS accepte la réponse du prouveur

Le tableau 17 met en regard les notions des deux outils.

| TLAPS | Isabelle/HOL | Différence |
|---|---|---|
| `F == ...` | `definition F where "F = ..."` | une définition d'Isabelle a un type |
| `ASSUME ... PROVE ...` | `assumes ... shows ...` | |
| `BY e1 DEF F` | `using e1 by (simp add: F_def)` | la méthode est toujours nommée |
| `OMITTED` | `sorry` | `sorry` laisse une trace dans les théorèmes qui en dépendent |
| module avec `CONSTANT` et `ASSUME` | `locale` | un exemple est à la section 15.3 |
| valeurs sans type | tout terme a un type | `1 = "a"` est mal typé |
| `CONSTANT`, `VARIABLE`, prime, `[]` | absents | à définir dans HOL (chapitre 14) |
| obligations envoyées à des prouveurs externes | preuve rejouée par le noyau | |

*Tableau 17. Correspondance entre TLAPS et Isabelle.*

La dernière ligne est la différence principale. Un succès de TLAPS signifie qu'un prouveur externe a répondu oui à une traduction de l'obligation. Un succès d'Isabelle signifie que le noyau a construit la preuve complète.

Les types ont aussi une conséquence : les valeurs de TLA+, qui n'en ont pas, doivent être représentées avec soin dans HOL (section 16.2).

### 13.4 Nous définissons `\EE`, alors que les formalisations existantes le postulent

Deux formalisations de TLA dans Isabelle/HOL existaient.

**HOL-TLA** (Stephan Merz, 1998) est distribuée avec Isabelle. Elle postule la logique temporelle, c'est-à-dire l'introduit par des axiomes. Son fichier `TLA.thy` contient en particulier un axiome d'introduction de `\EE`, un axiome d'existence d'une variable d'historique, et cet axiome d'élimination :

```isabelle
eexE:       "⟦ sigma ⊨ (∃∃x. F x); basevars vs;
               (⋀x. ⟦ basevars (x, vs); sigma ⊨ F x ⟧ ⟹ (G sigma)::bool)
            ⟧ ⟹ G sigma"
```

Les crochets `⟦ A; B ⟧ ⟹ C` signifient « si `A` et `B`, alors `C` ». `basevars (x, vs)` dit que `x` est une vraie variable, distincte de celles de `vs`. L'axiome se lit donc : si `sigma` satisfait `\EE x : F(x)`, et si, pour toute variable `x`, `F(x)` implique `G` pour `sigma`, alors `sigma` satisfait `G`.

**L'entrée TLA de l'Archive of Formal Proofs** (Gudmund Grov et Stephan Merz, 2011) définit les opérateurs temporels au lieu de les postuler. L'Archive of Formal Proofs, ou AFP, est un recueil relu de théories Isabelle. Cette entrée postule encore `\EE`. Les auteurs en donnent la raison dans `State.thy`.

> Our state representation above does not support this, hence we cannot encode Lamport's definition in our theory. Thus, we need to axiomatise quantification over (flexible) variables. Note that with a state representation supporting this, our theory should allow such an encoding.

Dans leur représentation, un état est un objet dont le contenu n'est pas connu, et une variable est une fonction qui en donne une valeur. On ne peut donc pas écrire « égal sauf pour `x` ». Nous avons choisi l'autre représentation : un état est une fonction des noms de variables vers les valeurs. La définition de Lamport s'écrit alors directement.

Le choix entre axiome et définition a une conséquence sur la confiance. Une définition ne peut pas rendre la logique contradictoire. Un axiome le peut, et le lecteur doit juger s'il est vrai. L'axiome `eexE` illustre ce point : il n'impose aucune condition sur `G`. Lu avec la définition (49), il est faux lorsque `G` est une action. C'est le contre-exemple de la section 3.3, prouvé dans notre théorie `Counterexamples`. Nous n'avons pas étudié si les axiomes de HOL-TLA se contredisent, et nous ne l'affirmons pas.

**Conséquence pratique.** Le lecteur n'a aucun axiome à croire sur `\EE`. Il lui reste à lire une définition et à juger si elle est celle de Lamport.

## 14. La définition de `\EE` et l'énoncé de l'élimination

Tout ce que la partie IV établit dépend d'une définition. Ce chapitre permet au lecteur de juger lui-même si elle est celle de Lamport. Il présente la représentation des formules, la définition de `\EE`, l'énoncé de l'élimination, puis un théorème qui réduit le risque d'une définition mal transcrite. Les fichiers sont ceux de la première session, `TLA_EE`.

### 14.1 Une formule est un ensemble de comportements

Une formule temporelle est vraie ou fausse d'un comportement. Elle est donc représentée par une fonction des comportements vers les booléens, c'est-à-dire par un ensemble de comportements.

```isabelle
type_synonym ('x, 'v) state    = "'x ⇒ 'v"
type_synonym ('x, 'v) behavior = "nat ⇒ ('x, 'v) state"
type_synonym ('x, 'v) formula  = "('x, 'v) behavior ⇒ bool"
```

`type_synonym` donne un nom à un type. Un état est une fonction des noms vers les valeurs. Un comportement est une suite infinie d'états, indexée par les entiers naturels `nat`.

Les opérateurs temporels deviennent des définitions ordinaires. Pour `[]`, la définition est la suivante.

```isabelle
definition Always
  where "(□F) = (λσ. ∀n. F (σ⁺ⁿ))"
```

`σ⁺ⁿ` est le comportement `σ` privé de ses `n` premiers états. La formule `□F` est donc vraie de `σ` si `F` est vraie de tous ses suffixes, comme dans *Specifying Systems*.

### 14.2 La définition en Isabelle est l'équation (49)

Voici la définition de `\EE`. L'indice `{x}` désigne la variable cachée ; l'éditeur d'Isabelle l'affiche en petit, sous le symbole `≃`.

```isabelle
definition EE :: "'x ⇒ ('x, 'v) formula ⇒ ('x, 'v) formula"
  where "(∃∃x: F) = (λσ. ∃ρ τ. σ ≈ ρ ∧ ρ ≃{x} τ ∧ τ ⊨ F)"
```

Le tableau 18 la compare aux trois lignes de la section 2.3.

| Équation (49), section 2.3 | Isabelle | Définition du symbole |
|---|---|---|
| il existe deux comportements ρ et τ | `∃ρ τ` | le type garantit que ce sont des comportements |
| ♮σ = ♮ρ | `σ ≈ ρ` | `stut_eq` : `σ ≈ τ ⟷ ♮σ = ♮τ` |
| ρ =ₓ τ | `ρ ≃{x} τ` | `Equal_except` : `∀n. ∀y. y ∉ {x} ⟶ ρ n y = τ n y` |
| τ satisfait `F` | `τ ⊨ F` | application de la formule |

*Tableau 18. La définition de Lamport et la nôtre, ligne à ligne.*

Il reste la définition de `♮`, qui enlève les répétitions. Lorsque `σ` cesse de changer, nous répétons le dernier état, comme dans l'article de Lamport. Le théorème `collapse_equation` établit que notre fonction satisfait l'équation récursive de cet article. Tous les autres énoncés de la première session découlent de ces définitions.

### 14.3 L'élimination a quatre conditions, et chacune est nécessaire à la preuve

Isabelle nomme par deux définitions les conditions de la section 9.2.

```isabelle
definition insensitive where
  "insensitive F ⟷ (∀σ τ. σ ≈ τ ⟶ (σ ⊨ F) = (τ ⊨ F))"
definition independent where
  "independent X F ⟷ (∀σ τ. σ ≃X τ ⟶ (σ ⊨ F) = (τ ⊨ F))"
```

`insensitive F` signifie que `F` est insensible au bégaiement. `independent {x} F` signifie que la valeur de `F` ne dépend pas de `x` : c'est la version sémantique de « `x` ne figure pas dans `F` ». Le théorème s'énonce alors ainsi.

```isabelle
theorem EE_elim:
  assumes "⊢ C ∧ F ⟶ G"
    and "insensitive C" "independent {x} C"
        "insensitive G" "independent {x} G"
  shows "⊢ C ∧ (∃∃x: F) ⟶ G"
```

`C` est la conjonction des hypothèses du contexte, `F` le corps du quantificateur et `G` le but. La première hypothèse est le lemme que l'utilisateur prouve, et la conclusion est le but une fois `\EE` éliminé. C'est le principe de la section 9.2. Rien n'y est demandé à `F` ; c'est le programme du chapitre 15 qui exige davantage.

La preuve en Isabelle compte une dizaine de lignes et suit les trois points de la section 9.2. Chacune des quatre conditions y sert une fois. L'annexe G.6 la reproduit avec un commentaire.

La condition de bégaiement sur le but ne peut pas être supprimée. Le théorème `elim_unsound_for_action_goal` construit deux variables, un corps et un but qui est une action, pour lesquels le lemme est valide et la conclusion ne l'est pas. Le théorème `elim_unsound_for_action_context` fait de même pour une hypothèse.

### 14.4 Avec l'indépendance et l'insensibilité, les règles déterminent `\EE`

Le risque principal est une définition mal transcrite. La comparaison du tableau 18 est faite à la main, et un théorème la complète.

Supposons `F` insensible au bégaiement. Considérons les formules `H` qui découlent de `F`, qui sont insensibles au bégaiement et qui ne dépendent pas de `x`. La formule `∃∃x: F` est l'une d'elles, et le théorème `EE_strongest` dit qu'elle implique toutes les autres. Le théorème `EE_unique` en tire que tout candidat `H` qui a ces trois propriétés et qui vérifie la règle d'élimination coïncide avec `∃∃x: F`.

Ainsi, un lecteur qui admet les règles d'introduction et d'élimination, et qui admet que `\EE x : F` ne doit dépendre ni de `x` ni des répétitions, obtient nécessairement le même opérateur que nous. Les deux règles seules ne suffiraient pas : la définition naïve de la section 2.2 les satisfait aussi, mais son résultat n'est pas insensible au bégaiement.

**Conséquence pratique.** Pour juger la définition, il suffit de lire le tableau 18. Pour la contrôler autrement, il suffit d'accepter les deux règles et les deux propriétés qui précèdent.

**Domaine de validité.** Les théorèmes de ce chapitre portent sur des formules vues comme des fonctions. Ils ne disent encore rien du texte d'une spécification, ni du programme qui le lit.

## 15. Le vérificateur est un programme prouvé

Le chapitre 14 parle de formules, alors que tlapm exécute un programme sur des textes. Ce chapitre établit le lien. Il va de la syntaxe au théorème de validité, puis au programme OCaml, et soumet enfin les deux étapes suivies au noyau d'Isabelle.

### 15.1 Un programme a besoin d'une syntaxe

Le théorème `EE_elim` a pour condition `insensitive G`. `G` y est une fonction, et la condition porte sur tous les comportements : aucun programme ne peut la décider. Un programme peut en revanche parcourir un texte. Il faut donc deux niveaux, que présente la figure 24.

![Figure 24. Syntaxe et sens](fig/fig24-deux-niveaux.svg)

*Figure 24. En haut, les objets que le programme manipule. En bas, ce qu'ils signifient. La flèche verte est le théorème à prouver.*

Le niveau du haut est celui des arbres, les *termes* du chapitre 11. Le niveau du bas est celui du chapitre 14. Une fonction, `eval`, fait passer du premier au second.

Voici l'essentiel des seize sortes de nœuds, dont plusieurs ont été rencontrées à la section 11.4.

```isabelle
datatype tm = TVar nat | TBool bool | TOp sym "tm list" | TEq tm tm
  | TNot tm | TAnd tm tm | TPrime tm | TSquare tm tm | TBox tm | TEE tm | ...
```

`datatype` définit un type par la liste des façons d'en construire les éléments. Le sens d'un arbre est ensuite défini nœud par nœud, avec quatre notations.

- `⟦e⟧ ξ σ` est la valeur de l'arbre `e` pour le comportement `σ`. `ξ` donne la valeur des constantes liées, comme le `c` de `\E c`.
- `𝒱` et `istrue` font le lien entre les booléens de HOL et ceux de TLA+, où `TRUE` est une valeur comme une autre. `𝒱` transforme un booléen de HOL en une telle valeur, et `istrue` fait l'inverse.
- `σ⁺¹` est le comportement `σ` privé de son premier état, donc le comportement vu depuis l'état suivant.
- `Ins 0 u ρ` est le comportement `ρ` auquel on ajoute une variable de numéro 0, dont les valeurs successives sont données par la suite `u`.

```isabelle
primrec eval where
  "⟦TVar i⟧ ξ σ      = σ 0 i"
| "⟦TEq a b⟧ ξ σ     = 𝒱 (⟦a⟧ ξ σ = ⟦b⟧ ξ σ)"
| "⟦TPrime e⟧ ξ σ    = ⟦e⟧ ξ (σ⁺¹)"
| "⟦TBox F⟧ ξ σ      = 𝒱 (∀n. istrue (⟦F⟧ ξ (σ⁺ⁿ)))"
| "⟦TEE F⟧ ξ σ       = 𝒱 (∃ρ u. σ ≈ ρ ∧ istrue (⟦F⟧ ξ (Ins 0 u ρ)))"
| ...
```

Appliquons cette définition à la formule `[](h = x)`, où `h` porte le numéro 0 et `x` le numéro 1. Son arbre est `TBox (TEq (TVar 0) (TVar 1))`.

1. La valeur de `TVar 0` pour un comportement est la valeur de `h` dans son premier état. Celle de `TVar 1` est la valeur de `x` dans ce même état.
2. La valeur de `TEq (TVar 0) (TVar 1)` est donc `TRUE` si `h` et `x` sont égales dans le premier état.
3. `TBox` demande que ce soit vrai pour `σ⁺ⁿ`, quel que soit `n`. Le premier état de `σ⁺ⁿ` est l'état `n` de `σ`.

La valeur de l'arbre est donc `TRUE` si `h = x` dans tous les états de `σ`. C'est bien le sens de `[](h = x)`.

La ligne de `TEE` est de nouveau l'équation (49). Au lieu de changer les valeurs d'une variable nommée `x`, on insère une nouvelle variable de numéro 0. Le théorème `denotes_EE` établit que, pour un corps insensible au bégaiement, les deux formes ont la même valeur.

### 15.2 Chaque condition devient une fonction accompagnée d'un théorème

La condition `insensitive` est remplacée par une fonction `si` sur les arbres, dont voici les lignes principales.

```isabelle
primrec si :: "tm ⇒ bool" where
  "si (TVar i) = True"
| "si (TAnd F G) = (si F ∧ si G)"
| "si (TPrime e) = (level e = 0)"
| "si (TSquare A v) = False"
| "si (TBox F) = (si F ∨ is_square F)"
| "si (TEE F) = si F"
| ...
```

Une variable est insensible au bégaiement. Une conjonction l'est si ses deux membres le sont. Un prime ne l'est que devant une constante. `[A]_v` seule ne l'est pas, mais `[][A]_v` l'est : c'est le rôle de `is_square` dans la ligne de `TBox`.

Un théorème lie cette fonction à la condition d'origine.

```isabelle
corollary si_insensitive: "si F ⟹ insensitive (holds ξ F)"
```

`holds ξ F` est la formule que désigne l'arbre `F`. L'implication va dans un seul sens, car une formule peut être insensible au bégaiement sans que `si` le reconnaisse. `x' = x \/ x' # x`, par exemple, est toujours vraie, et `si` répond non. Le vérificateur refuse alors une étape correcte ; il n'accepte pas d'étape incorrecte.

Les autres conditions suivent le même modèle. `level` calcule un niveau, `same` compare deux termes, `replace` substitue un témoin, et chacune a son théorème. La fonction `check` les combine. Pour `EEElim`, elle contrôle la forme générale des conditions de la section 11.4.

### 15.3 `checker_sound` : une réponse positive garantit l'obligation, si les marques sont justes

Le théorème principal relie la réponse du programme à la vérité de l'obligation.

```isabelle
theorem checker_sound:
  assumes "check r ob"
    and "⋀Γ G. ob = Obligation Γ G ⟹ derived_facts_ok ξ Γ"
  shows "valid_obligation ξ ob"
```

La première hypothèse est la réponse positive du programme, pour un certificat `r` et une obligation `ob`. Rien n'est demandé au certificat, et la recherche peut donc fournir n'importe quoi.

La deuxième hypothèse concerne les faits prouvés. `Γ` est la liste des hypothèses et des faits, `G` le but. `Derived ps k hs c` est un fait transmis comme prouvé : il déclare `k` variables, et affirme la conclusion `c` sous les hypothèses `ps` et `hs`. Les `ps` ne mentionnent pas les `k` variables ; les `hs` peuvent les mentionner. Pour `ASSUME P, NEW VARIABLE h, H(h) PROVE G`, `ps` est `[P]`, `k` vaut 1 et `hs` est `[H(h)]`. L'écriture `ob = Obligation Γ G` sert seulement à nommer les deux parties de `ob`.

```isabelle
derived_facts_ok ξ Γ ⟷ (∀ps k hs c. Derived ps k hs c ∈ set Γ ⟶
     (∀β. satisfies_assumptions ξ Γ β ⟶ fact_holds ξ ps k hs c β))
```

C'est la phrase de la section 9.2, écrite en Isabelle : tout fait transmis comme prouvé est vrai de tout comportement `β` qui satisfait toutes les hypothèses de `Γ`. Le vérificateur ne contrôle pas cette condition. tlapm doit la garantir en posant correctement les marques.

La conclusion a une définition d'une ligne.

```isabelle
valid_obligation ξ (Obligation Γ G) ⟷ (∀σ. satisfies_assumptions ξ Γ σ ⟶ holds ξ G σ)
```

Tout comportement qui satisfait les hypothèses satisfait donc le but. Le `β` de la deuxième hypothèse n'est pas le `σ` de la conclusion : l'élimination utilise les faits en τ, qui est un autre comportement.

Le théorème est énoncé dans une *locale*. C'est l'équivalent d'un module TLA+ avec des `CONSTANT` et des `ASSUME` : tout ce qui y est prouvé vaut pour toute interprétation des symboles qui satisfait les hypothèses de la locale. Ici, les symboles sont les opérateurs constants. Les hypothèses disent, par exemple, que `+` et `-` sont les opérations habituelles sur les nombres, et que deux tuples égaux ont les mêmes composantes. Seuls `EETrace` et `EEInsert` ont besoin de ces hypothèses. Les quatre autres règles demandent seulement que `𝒱` et `istrue` soient inverses l'un de l'autre sur les booléens.

### 15.4 Isabelle engendre le programme OCaml

`check` est une fonction de HOL. Pour l'exécuter dans tlapm, il faut un programme OCaml, que la commande `export_code` produit à partir des définitions. Voici le code engendré pour `si`, dans le fichier `ee_checker.ml`.

```ocaml
let rec si
  = function TVar i -> true
    | ...
    | TAnd (f, g) -> si f && si g
    | ...
    | TSquare (a, v) -> false
    | TBox f -> si f || is_square f
    | TEE f -> si f;;
```

Chaque équation de HOL devient un cas de la fonction OCaml. La traduction elle-même n'est pas prouvée. Il faut donc croire au générateur de code d'Isabelle, utilisé depuis de nombreuses années, et au compilateur OCaml.

Le script `export.sh --check` compare le fichier du dépôt avec ce qu'Isabelle engendre, et détecte ainsi une modification à la main. Il demande Isabelle, et échoue s'il ne le trouve pas. Un test du dépôt, `test/ocaml/export_test.ml`, fait un contrôle plus faible sans Isabelle : il détecte que les théories ou le programme ont changé l'un sans l'autre (section 17.4).

### 15.5 Les deux étapes suivies sont acceptées par le noyau d'Isabelle

La section 11.4 a montré l'obligation que tlapm envoie au vérificateur pour la ligne 103. Pour ce rapport, un script l'a recopiée dans une théorie Isabelle (`code/partie4/isabelle/Etape_Suivie.thy`), et le noyau a calculé `check`. Dans l'usage normal, tlapm exécute le programme OCaml, sans Isabelle.

```isabelle
theorem historique_accepted: "check EEElim historique"
  unfolding historique_def by code_simp
```

`historique` est l'obligation. `code_simp` évalue une fonction par simplification, et le noyau contrôle chaque pas. Ni le générateur de code ni OCaml n'interviennent. Le théorème `derniere_accepted` fait de même pour la ligne 112. Les obligations viennent de la première version complète (`2cd28190`) ; Isabelle a de nouveau accepté cette théorie avec les définitions de la version décrite (annexe E.8).

Le sens de l'étape s'obtient en appliquant `checker_sound`.

```isabelle
theorem historique_valid:
  assumes "⋀Γ G. historique = Obligation Γ G ⟹ derived_facts_ok ξ Γ"
  shows "valid_obligation ξ historique"
  using historique_accepted assms by (rule checker_sound)
```

En termes de TLA+ : si `<1>2` et `HistoryExists` sont vrais dans ce contexte, alors tout comportement qui satisfait `Low!Spec` satisfait `\EE shown, secret : High!Spec`. C'est ce que l'étape affirme.

Deux autres théorèmes du même fichier portent sur le refus de la section 11.5.

```isabelle
theorem refus_refused: "¬ check EEElim refus"
theorem refus_accepted_if_marked: "check EEElim (mark_as_proved refus)"
```

Le premier dit que l'étape est refusée. Dans le second, `mark_as_proved` transforme l'hypothèse `x' # x` en fait prouvé, sans rien changer d'autre. Le vérificateur accepte alors l'étape, et le théorème faux serait prouvé. La validité du résultat dépend donc des marques, que le vérificateur ne peut pas contrôler.

**Conséquence pratique.** Pour croire à une réponse positive du vérificateur, il n'est pas nécessaire de lire son code OCaml. Il faut lire la définition des arbres, `eval`, et les définitions de l'énoncé de `checker_sound`.

**Domaine de validité.** Restent hors de cette preuve la traduction vers les arbres, la pose des marques et le reste de tlapm. Le chapitre 16 traite les marques.

## 16. Les marques sont justes dans un modèle de tlapm, et les ensembles de ZFC conviennent comme valeurs

Le théorème `checker_sound` a deux hypothèses qui restent à établir : les faits marqués « prouvé » sont vrais, et les valeurs de TLA+ ont les propriétés demandées. Ce chapitre traite l'une puis l'autre. Il donne ensuite la taille du développement, puis réunit tous les maillons en une seule chaîne.

### 16.1 Un modèle de la génération des obligations établit que les marques sont justes

tlapm produit les obligations en parcourant la preuve, vue comme un arbre. Pour raisonner sur ce parcours, nous l'avons décrit dans Isabelle. La figure 25 présente cet arbre pour la preuve du quiz.

![Figure 25. Un arbre de preuve et ses obligations](fig/fig25-arbre.svg)

*Figure 25. À gauche, la preuve de `Implements` vue comme un arbre. À droite, le statut des principaux faits dans les obligations correspondantes. La flèche verte va de la preuve d'un fait vers la marque qui l'annonce.*

La flèche verte montre une difficulté. L'obligation de `<1>1` utilise un fait marqué « prouvé » qui n'est établi que par la suite de l'arbre. De façon générale, une obligation suppose les marques justes, et les marques sont justes si les obligations sont vraies. Il faut montrer que ce n'est pas un cercle.

Les nœuds de l'arbre sont les constructions du langage de preuve. Le modèle en retient huit, auxquelles les autres se ramènent, comme dans tlapm. Une fonction du modèle calcule les obligations d'un arbre, avec leurs contextes et leurs marques.

Une obligation est dite *acceptée* si, dès que les marques de son contexte sont justes, ses hypothèses impliquent son but. C'est tout ce qu'établit la réponse d'un prouveur. Le théorème suivant montre que cela suffit.

```isabelle
theorem module_sound:
  assumes "well_formed us"
    and "∀(Δ, H) ∈ module_obligations [] us. accepted Δ H"
  shows "(Γ, T) ∈ theorems [] us ⟹ sat given Γ ρ ⟹ T ρ"
    and "(Δ, H) ∈ module_obligations [] us ⟹ right Δ"
```

`us` est la liste des unités d'un module : déclarations, axiomes, théorèmes. `[]` est ici la liste vide, le contexte au début du module. Un couple `(Δ, H)` est une obligation de contexte `Δ` et de but `H`. `ρ` donne un comportement et des valeurs pour les constantes. Les deux hypothèses disent que le module est bien formé et que toutes ses obligations sont acceptées. Il y a deux conclusions.

- Tout théorème `T` du module est vrai dès que ses hypothèses, `sat given Γ ρ`, le sont.
- Dans toute obligation, toutes les marques sont justes : c'est le sens de `right Δ`.

La preuve est une récurrence sur l'arbre, dans l'ordre où les faits sont établis. Pour un `SUFFICES`, la suite de l'arbre est traitée avant l'obligation qui l'utilise. C'est ce qui exclut le cercle.

Ce résultat ne porte pas sur le code OCaml, mais sur un modèle écrit à partir du code, fonction par fonction. La correspondance a été établie par lecture et consignée dans un tableau de `proofs/README.md`. Une divergence reste donc possible. Par ailleurs, les points suivants sont hors du modèle.

- « Bien formé » contient deux hypothèses de fond : les axiomes du module ne dépendent pas de l'état, et les marques de temps calculées par tlapm sont justes. Le temps d'un `ASSUME ... PROVE` imbriqué et le test de constance d'une expression ne sont pas modélisés.
- Une formule est supposée garder sa valeur quand une nouvelle variable est déclarée. C'est vrai d'une formule *bien formée*, dont le corps de chaque `\EE` est insensible au bégaiement. `\EE y : z' # z` ne l'est pas. Si `z` est la seule variable et change un jour, on enlève les répétitions qui précèdent, et la formule est vraie. Si une autre variable change avant `z`, ces pas ne sont plus des répétitions, et la formule est fausse (`EE_action_depends_on_hidden`). Nous n'en avons pas tiré de théorème faux : le vérificateur contrôle ces corps dans presque toutes les règles, et les autres prouveurs y voient un atome.
- L'analyse, `INSTANCE`, `EXTENDS` et l'expansion des définitions sont supposées correctes. Le modèle part donc d'un module déjà élaboré, où chaque nom a son sens définitif (section 10.6). Un théorème importé avec un autre sens, comme `ValeurUn` dans l'exemple de cette section, est hors de sa portée.
- Les dernières corrections permettent de citer un théorème d'une instance avec paramètres (section 10.6.3). tlapm ajoute alors à l'obligation un fait marqué « prouvé », et contrôle le niveau des arguments. Le modèle ne contient pas ce cas, et le tableau de `proofs/README.md` n'en parle pas. Ce code est testé et relu, sans recherche de défauts depuis (section 18.3).
- Une preuve `OMITTED` donne une obligation que personne ne vérifie. Le théorème la suppose vraie. L'option `--summary` liste ces preuves.

La même session prouve trois résultats annoncés au chapitre 12 : la condition d'`ENABLEDrules` et sa nécessité, les réécritures d'`ENABLEDrewrites`, et la règle qui décide qu'une formule est vraie pour toujours.

### 16.2 Les ensembles de ZFC satisfont les propriétés demandées aux valeurs

`checker_sound` suppose certaines propriétés des nombres, des tuples et des fonctions. Une supposition contradictoire rendrait le théorème vide. Une supposition fausse des valeurs de TLA+ le rendrait inutile.

La propriété la plus forte vient de TRACE, qui enregistre un comportement entier dans une seule valeur (section 9.4).

```isabelle
assumes sequence_is_value: "⋀s. ∃t. ∀n. t⟦num n⟧ = s n"
```

Pour toute suite `s`, il existe une valeur `t` telle que `t[n]` soit `s(n)` pour tout entier `n`. TRACE exige cette propriété (`TRACE_needs_sequences`). Elle n'est pas vraie de tout ensemble de valeurs : si les valeurs étaient les seuls entiers, elle serait fausse, car il y a plus de suites d'entiers que d'entiers (`no_tla_values_on_nat`).

Nous avons d'abord prouvé que les propriétés sont cohérentes. Dans HOL seul, les fonctions des entiers vers les entiers conviennent comme valeurs, avec un codage de l'application (`tla_values_satisfiable`). Le théorème n'est donc pas vide.

Nous avons ensuite traité les valeurs de TLA+. Toute valeur y est un ensemble, au sens de la théorie de Zermelo-Fraenkel avec l'axiome du choix, notée ZFC. HOL ne contient pas ces ensembles. L'entrée `ZFC_in_HOL` de l'Archive of Formal Proofs (Lawrence Paulson, 2019) les ajoute, avec des axiomes. La session `TLA_EE_ZFC` y définit les entiers, les fonctions et les tuples, puis prouve `checker_sound_ZFC`, c'est-à-dire `checker_sound` pour ces valeurs.

La construction fixe des choix que TLA+ laisse ouverts, comme l'ensemble qui représente `0`. Avec nos choix, `<<>> = 0` est vraie. Le vérificateur n'utilise aucune égalité de ce genre.

### 16.3 Quatre sessions, 283 lignes d'énoncés à lire

Le tableau 19 résume les quatre sessions. Les durées, en minutes et secondes, viennent d'exécutions différentes sur une machine à quatre cœurs partagée ; elles donnent un ordre de grandeur (annexe E.8).

| Session | Théories | Résultat principal | Durée |
|---|---|---|---|
| `TLA_EE` | 8 | les six principes découlent de la définition (49) | 0:30 |
| `TLA_EE_Checker` | 8 | `checker_sound` | 1:17 à 1:54 |
| `TLA_EE_Proofs` | 11 | `module_sound` | 1:19 à 1:42 |
| `TLA_EE_ZFC` | 1 | `checker_sound_ZFC` | 2:38 |

*Tableau 19. Les quatre sessions Isabelle.*

L'ensemble compte 7 455 lignes, commentaires compris (`wc -l` sur les fichiers `.thy`). La lecture nécessaire est plus courte : le noyau contrôle les preuves, et il suffit de lire les définitions et les énoncés. Le script `tools/trusted_statements.py --short` en extrait 58, soit 283 lignes. Parmi eux figure la définition d'`assumptions`, dans `checker/Checker.thy`, qui dit quels éléments de `Γ` sont des hypothèses. Quatre petites définitions employées par ces énoncés ne sont pas imprimées. Elles tiennent en huit lignes de `Formulas.thy` : la notation `⊨`, la négation et la disjonction de formules, et l'abréviation `◇⟨A⟩_v`. Aucune n'apparaît dans l'énoncé de `checker_sound`. Le programme `check` n'est pas imprimé non plus ; il n'est pas nécessaire de le lire, puisque c'est lui que le théorème garantit.

L'ordre de lecture conseillé est le suivant : la définition de `\EE` (section 14.2), les arbres et `eval` (15.1), puis les définitions que contient l'énoncé de `checker_sound` (15.3).

### 16.4 La chaîne complète va de l'étape écrite au théorème vrai

Les théorèmes des chapitres 15 et 16 ont chacun une hypothèse que l'autre fournit. `checker_sound` suppose les marques justes, et `module_sound` les établit si toutes les obligations sont acceptées. Le théorème `checker_obligation_accepted` fait le lien. Il dit qu'une obligation du modèle est acceptée si le vérificateur répond oui sur une traduction *fidèle* de cette obligation. Une traduction est fidèle si elle transmet toutes les hypothèses, si elle ne marque « prouvé » que ce qui l'est, et si elle conserve le sens du but. C'est le contrat de la section 11.3.

La figure 26 présente la chaîne pour une étape comme `<1>2`.

![Figure 26. De l'étape écrite au théorème vrai](fig/fig26-chaine.svg)

*Figure 26. À gauche, ce dont on dispose à chaque stade. À droite, ce qui permet de passer au suivant. Vert : prouvé dans Isabelle ; orange : à croire.*

La chaîne se lit de haut en bas. L'étape écrite devient une obligation du vérificateur, qui répond oui. L'obligation est donc vraie, si les marques sont justes. Elle est par conséquent acceptée au sens du modèle, si la traduction est fidèle. Enfin, si toutes les obligations du module sont acceptées, ses théorèmes sont vrais et les marques étaient justes.

La preuve du quiz ne contient pas que des étapes sur `\EE`. LS4 et un solveur SMT établissent les autres, dont le lemme `Refinement`, qui contient l'essentiel du raisonnement. Pour croire au théorème `Implements`, il faut donc croire aux éléments suivants.

1. **Ce que l'on croyait déjà sans `\EE`** : l'analyse du texte, `EXTENDS` et `INSTANCE`, l'expansion des définitions, les traductions vers les prouveurs, et les prouveurs eux-mêmes. Le chapitre 12 a montré que cette partie contenait des défauts, et il faut supposer qu'il en reste.
2. **Ce qui a été ajouté et n'est pas prouvé** : 801 lignes d'OCaml écrites à la main, testées et relues, dont 581 pour la traduction vers les arbres, et l'accord entre le modèle des preuves et le code (établi par lecture, sauf pour les cas hors du modèle, section 16.1).
3. **Les outils de la preuve formelle** : le noyau d'Isabelle, son générateur de code et le compilateur OCaml.
4. **La bibliothèque** : l'égalité entre les énoncés que l'on cite et ceux qui sont prouvés, contrôlée par un script (section 8.6).
5. **Les propriétés des valeurs de TLA+** que suppose `checker_sound`, prouvées pour les ensembles de ZFC (section 16.2).
6. **La définition de `\EE`**, que le lecteur peut juger lui-même.

**Conséquence pratique.** D'après les défauts trouvés jusqu'ici, la partie la plus fragile d'une preuve avec `\EE` est le code commun à toutes les preuves TLAPS, et non les six principes ou leur vérificateur. Le tableau 20 (chapitre 17) est la liste de référence, avec la taille de chaque élément.
