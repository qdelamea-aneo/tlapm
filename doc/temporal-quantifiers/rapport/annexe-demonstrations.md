# Annexe G. Démonstrations

Cette annexe contient les démonstrations des affirmations des chapitres 2 à 9. Elles sont écrites pour être relues à la main. La section G.13 complète en outre l'exemple publié de la section 7.6. Quand un résultat est aussi prouvé par Isabelle ou par tlapm, le nom du théorème ou du module est indiqué. Une démonstration sans cette mention est un argument sur papier.

## G.1 Notations et fait préliminaire

Un comportement σ est une suite infinie d'états σ₀, σ₁, … L'écriture σ₀(x) désigne la valeur de `x` dans l'état σ₀. Pour une fonction d'état `t`, σ₀(t) est sa valeur dans cet état.

- **♮σ** est σ privé de ses pas de bégaiement, sauf la répétition finale s'il y en a une.
- **σ ≈ ρ** signifie ♮σ = ♮ρ. C'est une relation d'équivalence.
- **ρ =ₓ τ** signifie que, pour tout `n`, les états ρₙ et τₙ ont les mêmes valeurs pour toutes les variables autres que `x`. C'est aussi une relation d'équivalence.
- **σ ⊨ F** signifie que σ satisfait `F`.
- **`F` est insensible au bégaiement** si σ ≈ ρ et σ ⊨ `F` impliquent ρ ⊨ `F`.
- **`F` est indépendante de `x`** si ρ =ₓ τ et ρ ⊨ `F` impliquent τ ⊨ `F`. C'est le cas si `x` n'apparaît pas dans `F` et si le corps de chaque `\EE` et de chaque `\AA` de `F` est insensible au bégaiement (théorème Isabelle `independent_EE_other`).

**Fait 1.** Si ρ s'obtient à partir de σ en répétant chaque état un nombre fini de fois, au moins une, alors σ ≈ ρ.

*Démonstration.* Les pas ajoutés sont des pas de bégaiement. Leur suppression redonne la même suite de changements, dans le même ordre. Comme chaque état n'est répété qu'un nombre fini de fois, aucun changement n'est repoussé à l'infini. ∎ (Isabelle : `stut_slowdown`.)

Un tel ρ s'appelle un *ralentissement* de σ.

**Définition (49).** σ ⊨ `\EE x : F` si et seulement s'il existe ρ et τ tels que σ ≈ ρ, ρ =ₓ τ et τ ⊨ `F`.

## G.2 La définition naïve n'est pas insensible au bégaiement (section 2.2)

Notons `F` la formule `High(shown, secret)!Spec`. Soit σ un comportement où `x` vaut 0, 1, 0, 0, … et σ' le comportement obtenu en répétant le premier état : `x` y vaut 0, 0, 1, 0, 0, … Par le fait 1, σ ≈ σ'.

*σ' satisfait la formule au sens naïf.* On donne à `secret` les valeurs 0, 1, 0, 0, … et à `shown` les valeurs {}, {}, {1}, {1}, … Les trois premiers pas sont `Choose`, `Show` et `Clear`. Les suivants sont des pas de bégaiement.

*σ ne la satisfait pas.* Supposons des valeurs convenables. `Init` impose `secret = 0` dans l'état 0. Le premier pas change `x` ; ce n'est pas un bégaiement. `Choose` ne change pas `x`, et `Clear` demande `x # 0`. C'est donc un pas `Show`, qui demande `secret # 0` dans l'état 0. Contradiction. ∎

## G.3 La définition (49) est insensible au bégaiement (section 2.3)

Soit σ ⊨ `\EE x : F`, avec ρ et τ donnés par (49), et soit σ' ≈ σ. Alors σ' ≈ ρ par transitivité. Les mêmes ρ et τ montrent que σ' ⊨ `\EE x : F`. ∎ (Isabelle : `insensitive_EE`.) Rien n'est supposé de `F`.

**Il suffit d'ajouter des répétitions.** Supposons `F` insensible au bégaiement, et σ ⊨ `\EE x : F`. Alors le ρ de la définition peut être choisi parmi les ralentissements de σ.

*Démonstration.* Soient ρ et τ donnés par (49). Comme ♮σ = ♮ρ, les comportements σ et ρ passent par la même suite de valeurs, et chacun reste un certain nombre de pas sur chacune. Soit μ le comportement qui reste sur chaque valeur au moins aussi longtemps que σ et que ρ. C'est un ralentissement de σ, et aussi un ralentissement de ρ. En répétant de la même façon les états de τ, on obtient τ' tel que μ =ₓ τ' et τ ≈ τ' (fait 1). Comme `F` est insensible au bégaiement, τ' ⊨ `F`. ∎ (Isabelle : `EE_set_iff_slowdown`.)

**La définition imprimée dans *Specifying Systems*.** L'explication informelle de la page 110 est exacte : « adding and/or deleting stuttering steps and changing the value of x ». La définition formelle de la page 316 procède dans l'autre ordre : elle enlève d'abord les répétitions, puis compare les deux suites hors de `x`. Prenons un comportement où `x` passe de 0 à 1 et où rien d'autre ne change. Privé de ses répétitions, il a deux états. Si `x` valait 0 partout, il n'en resterait qu'un. Les deux suites n'ont pas la même longueur, donc la comparaison échoue, et `\EE x : [](x = 0)` serait fausse de ce comportement. (Isabelle : `printed_definition_wrong`, pour la formule de la page 316 lue comme le propose l'erratum de 2005.) L'erratum de 2016 change la définition. La version corrigée équivaut à l'équation (49) pour tout corps insensible au bégaiement (Isabelle : `EE_iff_erase`).

## G.4 Les formules 4 et 5 (section 2.5)

La section 2.5 donne la raison de chaque réponse, et le module `VraiFaux` contient les preuves en TLA+. Deux formules méritent un argument sémantique complet.

*Formule 4.* Soit σ quelconque, et ρ obtenu en répétant σ₀ une fois. On donne à `x` la valeur 0 dans l'état 0, et 1 dans tous les autres. Le premier pas fait passer `x` de 0 à 1 et ne change pas `y`. Pour les pas suivants, `x = 0` est faux dans l'état de départ, donc l'implication est vraie. ∎

*Formule 5.* Soit σ quelconque et ρ = σ. Dans l'état `n`, on donne à `x` la valeur de `y` immédiatement après son prochain changement, s'il y en a un après l'état `n`, et une valeur quelconque sinon. Si le pas de `n` à `n + 1` change `y`, il est ce prochain changement, donc `y' = x`. ∎

## G.5 Il n'existe pas de refinement mapping (section 3.6, tableau 3)

Un refinement mapping est une fonction `f` des états de la réalisation vers les valeurs des variables cachées. Elle envoie un état initial vers un état initial, et chaque pas vers un pas de la spécification ou vers un bégaiement. Un pas qui change `x` ne peut pas être envoyé vers un bégaiement.

**`QuizMemoire`.** La réalisation peut afficher 1 puis 5. On a f(0, 0) = {} par `Init`. Les pas `Show`, `Clear` et `Show` imposent successivement f(1, 1) = {1}, f(0, 1) = {1} et f(5, 5) = {1, 5}. Elle peut aussi afficher 4 puis 5, ce qui impose f(5, 5) = {4, 5}. Contradiction. ∎

**`QuizAnnonce`.** Depuis l'état initial (0, 0), la réalisation peut afficher 1 ou 2. Le pas `Show` demande f(0, 0) = 1 dans un cas et f(0, 0) = 2 dans l'autre. Contradiction. ∎

**`QuizPret`.** `Init` impose f(0, 0) = `FALSE`. Le premier pas affiche un nombre. C'est un pas `Show`, qui demande f(0, 0) = `TRUE`. Contradiction. ∎

**`QuizHigh`, avec deux des trois variables auxiliaires.** Les définitions de `h`, `p` et `s` sont celles du chapitre 7.

- *Sans `s`.* `Init` impose `secret = 0` dans l'état initial, et le premier pas est un pas `Show`, qui demande `secret # 0` dans cet état.
- *Sans `p`.* Après le pas inséré initial, l'état est `x = 0`, `last = 0`, `h = {}`, `s = 0`. Le pas suivant peut afficher 1 ou 2, et demande `secret` égal à ce nombre.
- *Sans `h`.* Considérons les suites affichées 1, 5, 7 et 4, 5, 7. Après 5, l'état est le même dans les deux cas : `x = 5`, `last = 5`, `p = 7`, `s = 0`. Or `shown` doit valoir {1, 5} dans un cas et {4, 5} dans l'autre.

Un choix de moins de deux variables se ramène à l'un de ces cas : une fonction de moins de variables est aussi une fonction de plus de variables. ∎

Le programme `code/recherche/variantes.py` confirme ces résultats pour les nombres 1 à 3 et 1 à 4.

## G.6 Les quatre règles (sections 9.1 à 9.3)

**Théorème 1 (introduction).** Soit `t` une fonction d'état. Pour un comportement σ, notons σ[x := t] le comportement où, dans chaque état, la valeur de `x` est remplacée par celle de `t`. Si σ[x := t] ⊨ `F`, alors σ ⊨ `\EE x : F`.

*Démonstration.* On prend ρ = σ et τ = σ[x := t]. On a σ ≈ σ, et σ =ₓ τ puisque seule `x` a changé. ∎ (Isabelle : `EE_intro`.)

**Lemme (texte et sens).** Notons `F(t)` le texte de `F` où `x` est remplacée par `t`. Supposons trois choses :

- `x` n'est primée dans aucun `ENABLED` de `F` ;
- le corps de chaque `\EE` et de chaque `\AA` de `F` est insensible au bégaiement ;
- aucune variable liée de `F` n'apparaît dans `t`.

Alors σ ⊨ `F(t)` équivaut à σ[x := t] ⊨ `F`.

*Démonstration, par récurrence sur `F`.*

- Pour la variable `x` : les deux membres sont la valeur de `t` dans le même état. Pour `x'` : la valeur de `t` dans l'état suivant.
- Pour les opérateurs constants, les connecteurs et `[]` : les deux membres se calculent de la même façon à partir des sous-formules. Le suffixe de σ[x := t] est en effet le suffixe de σ où `x` est remplacée par `t`.
- Pour `ENABLED A` où `x` n'est pas primée : le sens est « il existe un état `u` tel que le couple (σ₀, `u`) satisfait `A` ». La valeur de `x` dans `u` n'intervient pas. Les deux membres sont donc égaux.
- Pour `\EE y : F'`, on utilise un ralentissement ρ de σ. Répéter un état de σ répète aussi la valeur de `t`, donc ρ[x := t] est un ralentissement de σ[x := t]. De gauche à droite, le ralentissement ρ de σ et les valeurs de `y` donnent ainsi le ralentissement ρ[x := t] et les mêmes valeurs de `y`. Elles conviennent par l'hypothèse de récurrence, car `y` n'apparaît pas dans `t`.
- De droite à gauche, le comportement choisi pour σ[x := t] n'est pas forcément l'image d'un comportement égal à σ au bégaiement près : un pas de σ qui change seulement `x` peut être un bégaiement de σ[x := t], que (49) permet d'enlever. C'est ici que sert la deuxième supposition. Comme `F'` est insensible au bégaiement, on peut prendre un ralentissement de σ[x := t] (section G.3). C'est l'image d'un ralentissement de σ, et l'argument précédent s'applique. ∎ (Isabelle : `subst_connectives`, `subst_modalities`, `subst_ENABLED_unprimed`, `subst_EE`.)

**Théorème 2 (élimination).** Supposons que tout comportement qui satisfait `C` et `F` satisfait `G`. Supposons `C` et `G` insensibles au bégaiement et indépendantes de `x`. Alors tout comportement qui satisfait `C` et `\EE x : F` satisfait `G`.

La section 9.2 donne la démonstration. Voici le corps de la preuve en Isabelle. Elle est écrite pour un ensemble `X` de variables, dans le théorème `EE_set_elim`, dont `EE_elim` est le cas à une variable. `EE_set X` est la définition de `∃∃` pour l'ensemble `X`.

```isabelle
  fix σ
  assume "σ ⊨ C ∧ σ ⊨ EE_set X F"
  then obtain ρ τ where σ: "σ ⊨ C" and ρ: "σ ≈ ρ" and τ: "ρ ≃X τ" "τ ⊨ F"
    by (auto simp: EE_set_def)
  have "ρ ⊨ C" using C(1) ρ σ by (rule insensitive_stut)
  with C(2) τ(1) have "τ ⊨ C" by (rule independentD)
  then have "τ ⊨ G" using valid τ(2) by (simp add: valid_def Imp_def Conj_def)
  with G(2) Equal_except_sym[OF τ(1)] have "ρ ⊨ G" by (rule independentD)
  with G(1) stut_sym[OF ρ] show "σ ⊨ G" by (rule insensitive_stut)
```

| Ligne | Ce qu'elle établit | Condition utilisée |
|---|---|---|
| `obtain ρ τ` | les deux comportements fournis par la définition | |
| `ρ ⊨ C` | le contexte passe de σ à ρ | `C` insensible au bégaiement |
| `τ ⊨ C` | le contexte passe de ρ à τ | `C` indépendante de `x` |
| `τ ⊨ G` | l'implication s'applique en τ, où `C` et `F` sont vraies | |
| `ρ ⊨ G` | le but revient de τ à ρ | `G` indépendante de `x` |
| `σ ⊨ G` | le but revient de ρ à σ | `G` insensible au bégaiement |

`fix` et `obtain` sont les équivalents de `TAKE` et de `PICK`, et `with` ajoute des faits au précédent. ∎

**Théorème 3 (`\AA`).** (a) Si tout comportement qui satisfait `C` satisfait `F`, si `C` est insensible et indépendante de `x`, alors `C` implique `\AA x : F`. (b) `\AA x : F` implique que σ[x := t] ⊨ `F`, pour toute fonction d'état `t`.

*Démonstration.* (a) Les formules `C` et `~F` impliquent `FALSE`. Le théorème 2, avec `~F` pour `F` et `FALSE` pour `G`, donne : `C` et `\EE x : ~F` impliquent `FALSE`. (b) Si σ[x := t] ne satisfait pas `F`, elle satisfait `~F`, et le théorème 1 donne σ ⊨ `\EE x : ~F`. ∎ (Isabelle : `AA_intro`, `AA_elim`.)

## G.7 Les deux conditions sont nécessaires (sections 3.3 et 3.4)

**L'action.** Soit `Avant(x)` la formule `x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x, y>>`.

- `Avant(x)` implique `y' = y`. Dans l'état 0, `x = 0`. Si le premier pas est un bégaiement de `<<x, y>>`, alors `y' = y`. Sinon, l'implication donne `y' = y`.
- Tout comportement satisfait `\EE x : Avant(x)` : c'est la formule 4.
- Un comportement où `y` change dans le premier pas ne satisfait pas `y' = y`.

L'élimination vers le but `y' = y` serait donc fausse. ∎ (Isabelle : `elim_unsound_for_action_goal`. Le cas d'une action dans le contexte est `elim_unsound_for_action_context`.)

**`ENABLED`.** Soit `A(x)` l'action `x' # x /\ y' = y`.

- `ENABLED A(x)` est vraie dans tout état : l'état suivant garde `y` et change `x`. Donc `\EE x : []~ENABLED A(x)` est fausse dans tout comportement.
- `A(y)` est `y' # y /\ y' = y`, qui est contradictoire. Donc `[]~ENABLED A(y)` est vraie.

L'introduction par remplacement dans le texte serait donc fausse. ∎ (Isabelle : `ENABLED_intro_unsound` ; tlapm : théorème `Contraire` du module `Refus`.)

## G.8 TRACE (section 9.4)

**Théorème 4.** Supposons que toute suite infinie de valeurs `s` est une valeur : il existe une valeur `T` telle que `T[n]` est le `n`-ième terme de `s`, pour tout `n`. Alors tout comportement satisfait `\EE c, t : Trace(v, c, t)`.

*Démonstration.* Soit σ un comportement. Soit N(i) le nombre de pas avant l'état `i` qui changent `v`. On a N(0) = 0. De plus, N(i + 1) = N(i) + 1 si le pas `i` change `v`, et N(i + 1) = N(i) sinon. Si N(i) = N(j), alors `v` n'a pas changé entre les états `i` et `j`, donc σᵢ(v) = σⱼ(v).

Définissons la suite `s` ainsi : `s`(n) est σᵢ(v) pour un `i` quelconque tel que N(i) = n, s'il en existe un, et une valeur quelconque sinon. La remarque précédente montre que le choix de `i` est sans effet. Soit `T` la valeur associée à `s`.

Soit τ le comportement σ où, dans l'état `i`, la variable `c` vaut N(i) et la variable `t` vaut `T`. Alors :

- `c` vaut 0 dans l'état 0 ;
- si le pas `i` change `v`, il augmente `c` de 1 et ne change pas `t` ; sinon il ne change ni `c`, ni `t`, ni `v` ;
- dans l'état `i`, `t[c]` vaut `T`[N(i)] = σᵢ(v), qui est la valeur de `v`.

Donc τ ⊨ `Trace(v, c, t)`. On conclut avec ρ = σ. ∎ (Isabelle : `TRACE`.)

**Remarque.** L'hypothèse sur les suites est nécessaire. Soit une suite `s` dont deux termes consécutifs sont toujours différents. Le comportement où `v` prend les valeurs de `s` satisfait TRACE seulement s'il existe une valeur `t` telle que `t[n]` soit le terme `n` de `s`. Si les seules valeurs étaient les entiers, il y aurait trop peu de valeurs, par l'argument diagonal de Cantor. (Isabelle : `TRACE_needs_sequences`, `no_tla_values_on_nat`.)

## G.9 INSERT (section 9.5)

**Théorème 5.** Tout comportement où `k` est toujours un entier strictement positif satisfait `\EE s : Insert(v, k, s)`.

*Démonstration.* Soit σ un tel comportement, et K(i) la valeur de `k` dans l'état `i`. Soit ρ le comportement où chaque état σᵢ est présent K(i) + 1 fois de suite. Par le fait 1, σ ≈ ρ. Soit τ le comportement ρ où, dans la copie numéro `j` de σᵢ (de 0 à K(i)), la variable `s` vaut K(i) − j. Alors :

- dans l'état 0, `s` vaut K(0), la valeur de `k` ;
- à l'intérieur du groupe de σᵢ, `s # 0`, `v` ne change pas et `s` diminue de 1 ;
- entre deux groupes, `s = 0` dans l'état de départ, et `s` vaut K(i + 1) dans l'état d'arrivée, c'est-à-dire `k'` ;
- le dernier pas de chaque groupe est un pas `<<s = 0>>_s`, car K(i + 1) # 0. Il y a une infinité de groupes, donc une infinité de tels pas.

Donc τ ⊨ `Insert(v, k, s)`. ∎ (Isabelle : `INSERT`.)

**La prémisse est nécessaire.** Supposons `k` toujours nul, et `Insert(v, k, s)` vraie. Alors `s = 0` dans l'état 0. Si `s = 0`, un pas donne `s' = k' = 0` ou ne change pas `s`. Donc `s` vaut toujours 0 et ne change jamais, ce que `[]<><<s = 0>>_s` interdit. ∎ (Isabelle : `Insert_needs_premise`.)

## G.10 L'historique, la prophétie et le bégaiement à partir de TRACE et d'INSERT (chapitre 8)

Ces résultats sont prouvés par tlapm dans les modules `Aux*_proofs`. Nous en donnons le squelette. Celui de l'historique est dans la section 8.5.

**Prophétie, pour l'indice `d`.** Soit U(n) l'ensemble des `k >= n` tels que `Uses(d, t[k], t[k+1])`. Si U(n) n'est pas vide, soit `k` son plus petit élément ; la prédiction au rang `n` est une valeur de `Values` qui s'accorde avec le pas de `t[k]` à `t[k+1]`, s'il y en a une. Sinon, c'est un élément quelconque de `Values`. Le témoin est la prédiction au rang `c`.

- Si le pas numéro `c` n'utilise pas la prédiction, alors U(c) = U(c + 1). La prédiction ne change pas (lemme `GuessKept`).
- S'il l'utilise, `c` est le plus petit élément de U(c). La prémisse `Possible` fournit une valeur qui s'accorde avec ce pas, donc la prédiction s'accorde (lemme `GuessGood`).

Le pas numéro `c` est un vrai pas du comportement, donc la prémisse s'applique à lui. Pour un `k` que le comportement n'atteint pas, `t[k]` est quelconque, et aucun pas ne contredit la prédiction.

**Bégaiement.** Soit N le nombre de copies voulu après le changement numéro `c`, lu dans `t`. INSERT est appliqué au tuple `<<x, c, t>>` avec `k` égal à N + 1, qui n'est jamais nul. Il donne un compteur `s`. Un historique `q` du couple `<<x, s>>` est ensuite défini ainsi :

- au début, et après un changement de `x`, `q` vaut `s - 1`, soit N ;
- si `s` vient de repartir alors que `x` n'a pas changé, `q` vaut 0 ;
- sinon, `q` diminue de 1 s'il n'est pas nul.

L'invariant est : `q = 0` ou `q = s - 1`, et `s = 0` implique `q = 0`. Il en résulte que `x` ne change que si `q = 0`, que `q` décroît pendant les copies, et que `q = 0` une infinité de fois. C'est ce que demande `Steps`. ∎

## G.11 INSERT ne se déduit pas des cinq autres principes (section 9.5)

Interprétons `\EE` par la définition naïve : σ ⊨ `\EE x : F` s'il existe τ tel que σ =ₓ τ et τ ⊨ `F`. Interprétons `\AA` comme son dual.

- L'introduction reste vraie : la démonstration du théorème 1 prend ρ = σ.
- L'élimination reste vraie : dans la démonstration du théorème 2, on prend ρ = σ, et les passages entre σ et ρ disparaissent. Avec cette interprétation, une formule où `x` n'apparaît pas est toujours indépendante de `x`.
- Les règles de `\AA` s'en déduisent comme plus haut.
- TRACE reste vraie : la démonstration du théorème 4 prend ρ = σ.
- Les règles ordinaires de TLA restent vraies, car elles ne regardent pas à l'intérieur de `\EE`.
- INSERT devient fausse. Soit un comportement où `k` vaut toujours 1 et où `v` change dans le premier pas. Il faudrait `s = 1` dans l'état 0. Le premier pas change `v`, donc `<<s, v>>`. Comme `s # 0`, la formule demande `v' = v`. Contradiction.

Si INSERT pouvait être prouvée à partir des cinq autres principes, elle serait vraie dans cette interprétation. ∎

Le même raisonnement montre qu'aucun théorème qui a besoin d'un pas supplémentaire, comme celui de `PretRefine`, ne peut être prouvé sans INSERT.

## G.12 Les hypothèses du théorème de complétude d'Abadi et Lamport (section 9.6)

Cette section énonce un résultat publié, que nous n'avons pas prouvé de nouveau. Le théorème 2 de *The Existence of Refinement Mappings* dit ceci. Si une réalisation satisfait une spécification, alors on peut lui ajouter une variable d'historique et une variable de prophétie telles qu'un refinement mapping existe. Dans cet article, la variable de prophétie peut aussi introduire des pas. Le théorème a trois hypothèses.

- **La réalisation est fermée machine** (*machine closed*). Tout début de comportement permis par `Init` et `[][Next]_v` peut être prolongé en un comportement qui satisfait aussi les conditions de vivacité.
- **La spécification a un non-déterminisme interne fini** (*finite invisible nondeterminism*). Un début fini du comportement visible n'admet qu'un nombre fini de valeurs pour les variables cachées, aux répétitions près.
- **La spécification est intérieurement continue** (*internally continuous*). Si un comportement complet a sa partie visible permise, et si tous ses débuts sont permis, alors il est lui-même permis.

`QuizHigh` ne satisfait pas la deuxième hypothèse. Après le pas `Choose`, `x` vaut encore 0, et `secret` peut valoir n'importe quel entier non nul. La preuve du chapitre 7 existe pourtant, parce que l'ensemble `Values` de nos prophéties peut être infini.

## G.13 L'exemple du verrou : équivalence avec Peterson, coût et limites (section 7.6)

Cette section complète la section 7.6. Elle présente une équivalence plus forte que `Harmless`, puis le coût et les limites de l'exemple. Les preuves citées sont faites par tlapm.

**L'équivalence demande une prophétie.** L'en-tête de `LockHS` annonce une équivalence entre `Lock` et `Peterson`. Les théorèmes, même complétés par `Harmless`, disent moins : chacune des deux spécifications réalise l'autre, mais avec une correspondance différente dans chaque sens. Prenons un processus qui vient d'obtenir le verrou. `LockHS` le place en `a2`. Or le refinement mapping publié dans `Peterson` traduit `a2` par `l1` : le processus attend encore. Les deux traductions ne sont donc pas inverses l'une de l'autre.

Une équivalence utilise une seule correspondance, dans les deux sens :

```tla
THEOREM Equivalence ==
  Spec <=> \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn)
```

`Pet(ppc, c, turn)` est le module `Peterson`, dont la variable `pc` est renommée `ppc`. `Seen` dit que `<<pc, lock>>` est ce que montre le refinement mapping publié. Cette conjonction est indispensable. Sans elle, toutes les variables de Peterson seraient cachées, et la formule de droite dirait seulement que Peterson a un comportement. Elle serait donc vraie de tout comportement : l'implication de gauche à droite n'apprendrait rien, et l'équivalence serait fausse.

Le refinement mapping publié traduit `a1`, `a2` et `a3` par `l1`. Le verrou est donc pris au dernier des trois pas, `a3`, et les pas `a1` et `a2` doivent être insérés avant la prise. Il faut alors savoir, deux pas à l'avance, quel processus l'obtiendra. C'est la situation du chapitre 5, et le module `LockPetersonEquiv` ajoute une prophétie qui prédit ce processus. Comme celle du quiz, cette preuve emploie les trois sortes de variables auxiliaires.

**Le coût.** Les deux modules nouveaux, `LockHSExists` et `LockPetersonEquiv`, comptent 261 et 257 lignes, avec 232 obligations chacun. Chacun est vérifié en moins d'une minute.

- Les deux lemmes `Mapping`, qui sont les raffinements, occupent environ 60 et 100 lignes.
- Les lemmes d'existence et les théorèmes qui contiennent `\EE` occupent environ 85 lignes en tout.
- Environ 150 lignes, commentaires compris, prouvent de nouveau ce que les modules publiés prouvent déjà.
- Le reste contient les en-têtes, les définitions et les commentaires.

**La répétition.** Elle a deux causes, et la première n'existe plus. Sous un `\EE`, l'instance a nécessairement des paramètres, comme `HS(h_turn, s)`. Or, quand ces modules ont été écrits, tlapm ne permettait pas de citer un théorème *temporel* d'une telle instance avec des variables. L'amont a cette limite et l'annonce par le message « Such theorems will be forcibly hidden and cannot be cited ». La version décrite accepte la citation, avec les deux analyseurs :

```tla
BY HS(h_turn, s)!AddingVariables, PTL
   DEF Spec, Init, Next, vars, proc, l0, l1, cs, l2, ProcSet,
       HS!Spec, HS!Init, HS!Next, HS!vars, HS!proc, HS!l0, HS!l1, HS!cs, HS!l2, HS!ProcSet
```

Les `DEF` sont nécessaires, car la conclusion du théorème cité est le `Spec` de l'instance, `HS!Spec`. Ce n'est pas celui de `Lock`. Les modules du dépôt n'ont pas été récrits, et leurs commentaires décrivent encore l'ancienne limite. Avec ces citations, ils passent de 261 et 257 lignes à 255 et 217 (`code/exemples_publies/sans_repetition/`).

La seconde cause demeure. Le théorème `SpecHS => P!Spec` n'a pas de nom dans le module publié, et ne peut donc pas être cité. Sa nouvelle preuve occupe environ 80 lignes, la moitié de la répétition.

**L'analyseur SANY.** Avec SANY, l'amont s'arrête sur `LockHS` avec le message `Operator "top" not found`, à cause d'un `INSTANCE` sans nom. La version décrite lit les modules publiés sans modification. Elle prouve toutes leurs obligations, dont les 279 de `LockHS`, et celles des deux modules nouveaux, avec chaque analyseur. Certaines étapes publiées sont toutefois proches du délai accordé aux prouveurs. Sur une machine chargée, deux obligations de `LockHS` ont ainsi échoué une fois avec SANY. Il faut alors relancer la vérification sur une machine libre.

**Domaine de validité.** Ces résultats portent sur deux processus et sur la sûreté : les spécifications n'ont pas de condition d'équité. Que `Harmless` soit faux pour `LockHSBad` n'est pas un théorème de tlapm : ce sont les deux modèles TLC de la section 7.6.2 qui l'établissent. La propriété qu'ils vérifient ne parle que de `pc`, et cacher `h_turn` et `s` n'y change donc rien. L'auteur de l'exemple n'a pas relu ce travail.
