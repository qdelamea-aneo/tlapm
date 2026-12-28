# Annexe F. Défauts de tlapm trouvés pendant ce travail

Cette annexe sert à juger si une preuve existante, ou une construction que l'on veut employer, est touchée par un défaut. Sauf mention contraire, un défaut des sections F.1 et F.2 permet de prouver un théorème faux. Le chapitre 12 en explique plusieurs en détail.

## F.1 Défauts de l'amont corrigés

Les sections F.1.1 à F.1.4 donnent les défauts que `2cd28190`, la première version complète de ce travail, corrigeait déjà. La section F.1.5 ajoute deux cas de cette même version, dont le test a une autre forme. La section F.1.6 donne les défauts corrigés depuis, à la suite des recherches du chapitre 18.

Le nombre de lignes ne donne pas le nombre de causes de la section 18.3. Les cinq premiers tableaux ont 26 lignes, alors que ce compte leur en laisserait 24 : 103, moins les 25 de la section F.2 et les 54 de la section F.1.6. Les deux relevés diffèrent dans les deux sens. Une ligne réunit parfois plusieurs causes. Et plusieurs défauts, comme ceux des tickets #310 et #376, étaient connus ou ont été trouvés avant les recherches que compte la figure 28.

Dans les quatre premiers tableaux, la deuxième colonne est mesurée. Elle donne le nombre de tests de `2cd28190`, donc de théorèmes faux, que l'amont prouve entièrement avec l'analyseur par défaut. La version décrite n'en prouve aucun : elle refuse l'étape, ou un prouveur atteint son délai (section 12.5).

La colonne « ticket » se fonde sur un relevé des 385 tickets et demandes de fusion du projet, fait le 23 décembre 2026. « Non trouvé » signifie qu'aucun ne décrit le défaut dans ce relevé. Les tests sont dans `test/soundness_tests/`, et leur nom se termine par `_stest.tla`.

### F.1.1 Modules instanciés

| Défaut | Fichiers | Ticket | Tests |
|---|---|---|---|
| Après `INSTANCE`, une hypothèse imbriquée garde la marque « toujours » qu'elle avait avec des constantes | 24 | non trouvé | `instance_time*` |
| Dans `ENABLED` ou `\cdot` d'un module instancié, un prime est perdu ou un paramètre reste libre | 14 | non trouvé | `instance_enabled*`, `instance_cdot*`, `instance_parameter*` |
| Une définition créée par `INSTANCE` dans une preuve est prise pour une constante | 8 | non trouvé | `define_instance*` |
| `ENABLED` ou `\cdot` sous deux `INSTANCE` est lié à une définition factice égale à `FALSE` | 4 | #250, voisin | `instance_wrapper*` |
| L'hypothèse d'un module constant instancié est enregistrée comme toujours vraie | 3 | non trouvé | `instance_assumption*` |
| Un théorème nommé décale les définitions d'une instance paramétrée | 2 | #385 | `instance_named*` |
| Une fonction définie par `LET` dans un module instancié a ses variables décalées | 1 | non trouvé | `instance_let_function*` |

### F.1.2 Variables confondues

| Défaut | Fichiers | Ticket | Tests |
|---|---|---|---|
| Une formule remplacée par un atome ne distingue pas une variable liée d'une déclaration de même nom | 20 | #310 | `coalesce_capture*`, `issue310*` |
| Une hypothèse `ASSUME NEW` imbriquée perd sa déclaration, ou laisse `x'` libre | 17 | non trouvé | `nested_sequent*` |
| `LevelComparison` (section 17.3) compare les déclarations par leur nom | 7 | non trouvé | `levelcomparison*`, sauf `levelcomparison_case*` |
| L'expansion d'`ENABLED` confond des variables par leur nom, décale un numéro ou ne visite pas un argument | 4 | non trouvé | `enabled_*` |
| Deux déclarations de même nom sont confondues | 2 | #387 pour SMT | `repeated_declaration*`, `issue387*` |
| L'ordre des arguments d'un symbole dépend de l'ordre des déclarations | 1 | #376 | `coalesce_arg*` |
| Une étiquette (`lab ::`, le nom d'une partie d'une expression) omet une constante liée sous `\EE` | 1 | non trouvé | `label_temporal*` |

### F.1.3 Constantes, primes et niveaux

| Défaut | Fichiers | Ticket | Tests |
|---|---|---|---|
| Le paramètre d'un `LAMBDA` ou un argument opérateur est pris pour une constante | 9 | non trouvé | `lambda_parameter*`, `operator_argument*`, `enabledrewrites_lambda*` |
| Une égalité est utilisée sous `\EE` ou `\AA` comme si l'opérateur était leibnizien | 3 | #355, voisin | `substitutivity*` |
| Un prime est distribué sur les arguments d'un opérateur pour lequel ce n'est pas permis | 2 | #355, voisin | `primed_declared*`, `prime_operator*` |
| `NEW c \in S` est accepté comme borne constante quand `S` est temporel | 1 | non trouvé | `new_bound*` |

### F.1.4 Règles et traductions

| Défaut | Fichiers | Ticket | Tests |
|---|---|---|---|
| `ENABLEDrules` accepte un fait qui dépend d'une hypothèse sur l'état suivant (section 12.1) | 8 | non trouvé | `enabledrules*` |
| `WF` et `SF` sont transmis à Isabelle sans leurs arguments | 5 | non trouvé | `coalesce_fair*` |
| Un théorème cité dans sa propre preuve est enregistré comme toujours vrai (section 12.3) | 5 | non trouvé | `theorem_cited*` |
| La comparaison de deux `CASE` s'arrête à la première branche | 3 | #388 pour `LevelComparison` | `levelcomparison_case*`, `case_equality*` |
| `ENABLEDrewrites` perd `ENABLED` devant un `CASE` | 3 | #389 | `enabledrewrites_case*` |
| `ENABLEDrewrites` traite comme booléenne une expression qui ne l'est pas (section 12.4) | 1 | non trouvé | `enabledrewrites_not_boolean*` |

La somme des quatre tableaux est 148, sur les 425 tests que contenait `2cd28190`. L'amont en prouvait un de plus : il contenait un mot en trop après une expression, que l'analyseur par défaut ignorait. Ce défaut est corrigé depuis (section F.1.6).

### F.1.5 Défauts dont le test a une autre forme

Deux défauts ont des tests nommés `*_test.tla`. Ils comparent la réponse de tlapm à un résultat attendu, et ne comptent pas parmi les fichiers de théorèmes faux.

| Défaut | Constat en amont | Tests |
|---|---|---|
| Un `LET` passé à un module constant cache un prime ou une variable | `THEOREM FALSE` prouvé en 10 obligations, avec les deux analyseurs (section 12.2) | `instance_operator_leibniz_let*` |
| Un module constant dont le théorème contient `NEW y \in {c'}` est instancié sans contrôle | `x' = x` prouvé en 5 obligations avec l'analyseur par défaut ; SANY rejette le module | `instance_constant_level_domain*` |

### F.1.6 Défauts corrigés depuis `2cd28190`

Ce tableau réunit 54 causes présentes en amont. La plupart viennent de la campagne 4 et des recherches suivantes. La colonne « repères » renvoie aux lignes de [defauts.md](defauts.md), qui donne pour chacune un exemple et le commit. Une *partie nommée* est une expression comme `G!1` (section 18.2). « Refusé » signifie que la version décrite affiche une erreur, au lieu de lire l'énoncé de travers.

| Défaut | Analyseur | Repères | Tests |
|---|---|---|---|
| Deux modules étendus, ou un module et son sous-module, ont une définition, une variable, un sous-module ou un `ASSUME` de même nom ; tlapm prend l'un pour l'autre | les deux | C401 à C404, F02, N03 | `extends_*`, `instance_assumption_*_name*`, `names_*` |
| Deux définitions presque identiques sont réunies en une seule | par défaut | R217 | `definition_*_merge*` |
| `INSTANCE` redéfinit un nom, ou rend visible un nom `LOCAL` | les deux | R219, R220 | `instance_local_*`, `instance_unnamed_redefines*` |
| `INSTANCE U WITH c <- 5` remplace `c` dans le sous-module `U`, mais non dans les définitions qu'il emprunte au module englobant | SANY | N12 | `names_instance_definition*` |
| Dans `LET J == INSTANCE A`, un nom de `A` prend le sens qu'il a dans le module principal | SANY | G07, G08 | `instance_let_*` |
| Une partie nommée désigne une autre expression qu'en TLA+ | selon le cas ; H01 avec les deux | C411, C412, R208 à R213, R222, F04, F05, S01 à S04, G01 à G03, H01, V02, V03 | `subexpression_*`, `step_at_bound_variable*` ; cinq cas sont refusés (R212, S02, S03, G03, H01) |
| Une instance donne un théorème sans son hypothèse, ou décale les variables d'une définition | les deux ; C407 par défaut | C407, R215 | `instance_theorem_name*`, `let_instance_theorem_name*` |
| Un opérateur passé en argument lie une variable sous `ENABLED` ou `\cdot`, dans un module instancié | les deux | L02 | `instance_*_operator_parameter*` |
| Un fait cité est comparé au but sans distinguer deux variables de même nom (section 12.6) | les deux | C406 | `cited_fact_capture*` |
| `NEW x` dans la portée d'un autre `NEW x` ne désigne pas la variable que SANY choisit ; refusé | les deux | R223 | `new_declared_twice*` |
| Le résultat enregistré d'une étape sert pour une étape différente | les deux ; E03 par défaut | E02 à E04 | `fingerprint_*` |
| Deux formules ou deux noms différents ont le même symbole dans le fichier SMT, ou un caractère spécial y termine un nom | les deux | R201 à R204 | `smt_*` |
| Une chaîne avec des apostrophes, ou un code comme `"\065"`, change de sens dans Isabelle ; le second cas est refusé | les deux ; R207 par défaut | R206, R207 | `isabelle_string_quotes*`, `string_escape*` |
| Un fichier de l'utilisateur nommé comme un module standard est remplacé sans message ; refusé avec `EXTENDS Integers` | SANY ; R221 avec les deux | C410, R221 | `local_standard_module*`, `standard_module_replaced*` |
| Un mot en trop après une expression est ignoré ; un grand nombre hexadécimal est mal lu | par défaut | A01, C409 | `trailing_identifier*`, `hexadecimal_overflow*` |
| `[]ASSUME ... []PROVE ...` est lu sans ses `[]` ; refusé | SANY | R214 | `assume_prove_boxed*` |
| La condition `"$Other"` d'une branche `CASE`, qui est une chaîne, est lue comme `OTHER` | SANY | V04 | `case_other_*` |
| Un module présent dans deux répertoires est pris dans le mauvais, sans message | les deux | V05 | `search_path_test`, `search_path_root_test` |

La suite de tests contient 130 théorèmes faux qui n'étaient pas dans celle de `2cd28190`, pour ces causes, pour celles de la section F.2, et pour de nouvelles formes des défauts de la section F.1.3. Nous en avons exécuté 129 avec l'amont et l'analyseur par défaut : 35 sont prouvés, 53 sont refusés, et 41 donnent une erreur. Beaucoup ne montrent le défaut qu'avec SANY, ou ne concernent que nos corrections. Les résultats sont dans `code/partie5/tests_nouveaux/`. Des 148 fichiers des sections F.1.1 à F.1.4, un seul a changé de résultat (`issue387_repeated_declaration_smt_stest`), parce que nous l'avons modifié. L'amont prouve donc 182 des 554 théorèmes faux de la version décrite (section 12.5).

## F.2 Défauts introduits ou rendus atteignables par ce travail, puis corrigés

Ces défauts n'existaient pas en amont, ou ne pouvaient pas y être atteints. Presque tous ont été trouvés par des relectures et des recherches séparées, et non par les tests qui accompagnaient les corrections. Il y en a 25. Les six premiers ont été corrigés avant `2cd28190`.

| Défaut | Origine |
|---|---|
| Un critère de l'instanciation pour PTL manquait dans l'empreinte ; un résultat enregistré pouvait être réutilisé à tort (section 10.4) | correction du remplacement des formules par des atomes |
| Une forme fausse apparaissait dans l'expansion d'`ENABLED` à travers deux `INSTANCE` | correction qui rend cette expansion possible |
| `WF` et `SF` étaient mal instanciés dans certaines définitions, ce qui prouvait `FALSE` | correction qui rend ces modules instanciables |
| Le défaut des `LAMBDA` s'étendait aux instances | même correction |
| La première version du vérificateur, écrite à la main, dépliait une forme interne d'`ENABLED` en `FALSE` | vérificateur remplacé depuis par la version prouvée |
| Dans cette même version, une fonction de niveau était trop permissive ; le défaut demandait un `INSTANCE` que SANY refuse | même vérificateur |

Les 19 suivants ont été corrigés après `2cd28190`. La troisième colonne dit lesquels des deux états poussés auparavant, `2cd28190` et `33283c5c`, les contiennent. « Aucun » signifie que le défaut n'a existé que dans des versions de travail.

| Défaut | Repère | Présent dans |
|---|---|---|
| Avec SANY, un sous-module qui étend un module déjà étendu reçoit une seconde copie de ses variables | C405 | `2cd28190` |
| `I(a)!T!1` désigne l'hypothèse du module au lieu de la première partie du théorème | R216 | `2cd28190` |
| Sous `ENABLED` ou `\cdot`, un prime qui vient d'une autre définition est ignoré par `INSTANCE` | L03 | les deux |
| Une définition masquée est modifiée avant l'envoi au prouveur, sans que l'empreinte le note | E01 | les deux |
| Avec SANY, une partie nommée dans une instance contient un `ENABLED` dont l'argument est remplacé trop tôt ; refusé | G05 | les deux |
| `I!G!1!1` est cherché dans une définition qu'`INSTANCE` a déjà développée ; refusé | G06 | les deux |
| Un nom d'un sous-module reçoit le sens d'une définition écrite après lui ; `FALSE` est prouvé (section 18.3) | F01 | `33283c5c` |
| Une variable déclarée de nouveau dans un sous-module devient une autre variable | F03 | `33283c5c` |
| Le numéro de version des empreintes n'avait pas changé avec les traductions ; un ancien fichier fait encore prouver `FALSE` | F06 | `33283c5c` |
| Un sous-module étendu est relu avec les définitions écrites après lui | R218 | aucun |
| Deux déclarations, ou deux sous-modules de même nom, sont confondus | N01, N02 | aucun |
| Avec SANY, les modules étendus sont pris dans l'ordre alphabétique | N04 | aucun |
| Dans un sous-module, `ENABLED` est développé avant que deux copies d'une variable soient réunies, ou après son remplacement par une constante | N09, N11 | aucun |
| Une hypothèse écrite après un théorème est comptée comme connue de lui | N10 | aucun |
| Avec SANY, un module instancié est cherché par son nom, et un autre de même nom est trouvé | H02 | aucun |
| Deux définitions de même texte, dans deux modules étendus, sont réunies ; un nom copié par `INSTANCE` désigne alors une variable sans rapport ; `FALSE` est prouvé | V01 | aucun |
| Avec SANY, les modules qu'étend un module placé dans une archive jar sont pris dans l'ordre alphabétique | V06 | aucun |

Une correction de quelques centaines de lignes dans tlapm peut donc créer un nouveau défaut. Une recherche indépendante est nécessaire après chacune. Les dernières corrections n'en ont pas eu (section 18.3).

## F.3 Autres erreurs corrigées

Ces erreurs provoquent un arrêt, une boucle ou un refus injustifié. Nous n'en avons pas tiré de théorème faux.

| Erreur | Test ou observation |
|---|---|
| `ENABLEDrewrites` ne termine pas sur `ENABLED (x' = 0 /\ x' = 1)` | `test/fast/enabled_cdot/ENABLEDrewrites_test.tla` |
| Un indice de niveau action, `[A]_(x')`, arrête tlapm sur une assertion | `test/fast/language/subscript_level_test.tla` |
| `I(a) == INSTANCE M`, où `M` contient un `ASSUME`, arrête tlapm quand on cite `I(2)!T` | corrigé avec les deux analyseurs |
| Avec SANY, `I(2)!T` perd ses arguments et devient `I!T` | corrigé |
| Avec SANY, `DEF I!A` arrête tlapm quand `A` est un `ASSUME` nommé | corrigé |
| Le calcul de constance oublie une hypothèse déjà marquée | défaut sans effet observé, trouvé par lecture |
| Un `INSTANCE` placé dans un `LET` est mal traité | `test/fast/regression/let_instance_in_definition_test.tla` |
| `(ENABLED A)'`, dans un module instancié, arrête tlapm (`ARITY`) ; introduit par ce travail | corrigé après `2cd28190` |
| Une déclaration avec un tuple, `\E <<a, b>> \in S`, arrête tlapm avec SANY | corrigé après `2cd28190` |
| Avec SANY, certains `INSTANCE` sans nom, ou d'un sous-module, arrêtent tlapm | corrigé ; `LockHS` est lu (section 7.6) |
| Avec SANY, `BagsTheorems_proofs`, de la bibliothèque, est rejeté | corrigé |
| `EEIntro` refuse une conjonction dans une autre ; introduit par ce travail | corrigé dans le vérificateur prouvé |
| Un opérateur passé en argument, comme `+`, fait refuser une étape juste ; introduit par ce travail | corrigé (section 18.5) |
| Les commentaires `(*{_}*)` et `(*{suppress}*)` retirent une obligation sans le dire | un avertissement, et l'obligation compte comme omise |
| tlapm garde en mémoire tous les contextes du calcul des niveaux | corrigé (section 19.1) |
| Un théorème d'une instance paramétrée, comme `I(h)!L`, ne peut pas être cité quand il est temporel et que `h` est une variable, ou quand le module a un `ASSUME` ; en partie introduit par ce travail | `instance_parameter_theorem_cite_test.tla` (annexe G.13) |
| Avec SANY, une définition d'un `LET` égale à un théorème d'une instance du même `LET` arrête tlapm | `instance_let_facts_test.tla` |
| Un délai dépassé pendant la préparation d'une obligation arrête tlapm | corrigé |
| Un grand nombre, comme 1099511627775, arrête tlapm quand il est envoyé à Zenon, à LS4 ou à Isabelle | `test/fast/regression/large_number_test.tla` ; refusé avec un message au-delà de 100 000 |
| Avec SANY, `I!\leq` et les autres opérateurs qui ont deux noms arrêtent tlapm | `operator_names_test.tla` |
| Avec SANY, un module écrit après le premier dans le fichier est refusé s'il étend deux modules ; introduit par nos dernières corrections | `test/fast/language/search_path/search_path_one_file_test.tla` |

## F.4 Limites connues de la version décrite

Nous ne connaissons pas de théorème faux que la version décrite accepte dans un module légal. Mais chaque recherche a trouvé quelque chose, y compris la dernière, terminée le 27 décembre 2026. Les corrections de ces défauts ont été testées et relues, mais non attaquées (section 18.3). Cette liste est donc sans doute incomplète. Elle contient des refus, des comportements à connaître et des points laissés ouverts.

### F.4.1 Formes refusées avec un message d'erreur

Pour ces formes, tlapm s'arrête au lieu de choisir un sens. SANY les accepte presque toutes, le plus souvent avec un avertissement.

| Forme refusée | Remède |
|---|---|
| `INSTANCE M`, où `M` étend deux modules qui déclarent chacun une constante ou une variable de même nom | déclarer ce nom dans un module que les deux étendent |
| `EXTENDS N` ou `INSTANCE N`, où `N` est à la fois un fichier et un sous-module d'un module étendu, ou un sous-module de deux modules étendus | changer un des deux noms |
| Un nom qui a deux sens de natures différentes dans deux modules étendus, comme une définition et un théorème | changer un des deux noms ; SANY le refuse aussi |
| Un fichier `Naturals.tla` de l'utilisateur, à côté de `EXTENDS Integers` | le renommer, ou l'ignorer avec l'option `--prefer-stdlib` |
| Des modules qui s'instancient l'un l'autre | aucun |
| `NEW x` dans la portée d'un autre `NEW x` | changer un des deux noms |
| Avec SANY, une partie nommée qui contient un nom ambigu, masqué ou `LOCAL` à un autre module | donner un nom à la partie dans son module d'origine |
| Une partie nommée cherchée dans un `LAMBDA`, ou dans un appel qu'`INSTANCE` a déjà développé, comme `I!G!1!1` | même remède |
| Avec l'analyseur par défaut, une étiquette écrite deux fois dans la même définition | changer une des deux étiquettes ; SANY refuse aussi le module |
| `[]ASSUME ... []PROVE ...`, et une chaîne avec un code comme `"\065"` | écrire l'énoncé, ou le caractère, sans cette forme |
| `TAKE` et `PICK` avec un tuple ; `RECURSIVE` ; `<1>1!1` quand l'étape est un `SUFFICES` | séparer le tuple ; employer une fonction récursive ; nommer la formule |

La troisième ligne et celle des modules circulaires ne perdent rien : aucun sens raisonnable n'existe.

### F.4.2 Comportements à connaître

- **Un théorème d'instance peut recevoir une hypothèse inutilisable.** Le cas se produit quand un sous-module et le module qui l'entoure étendent tous deux le module qui déclare une constante. Exemple : `A` contient `CONSTANT c`. Le module principal étend `A`, suppose `c > 5`, et contient un sous-module `U` qui étend aussi `A`. Après `INSTANCE U WITH c <- 3`, les théorèmes obtenus supposent `3 > 5`. Ils sont vrais, mais inutiles. tlapm affiche un avertissement. L'amont les donne sans hypothèse, ce qui permet de prouver `FALSE`.
- **Citer un théorème d'instance peut demander de citer aussi l'hypothèse de son module.** Si `BY I!T` échoue, il faut d'abord prouver l'hypothèse, `<1>1. I!Ax`, puis écrire `BY <1>1, I!T`.
- **Deux modules étendus peuvent donner deux sens à un nom.** Le premier cité par `EXTENDS` l'emporte, comme avec SANY, et tlapm affiche un avertissement.
- **L'analyseur par défaut accepte certains modules illégaux.** Par exemple, la borne d'un quantificateur peut contenir une variable du même quantificateur : `\E <<a, b>> \in S, c \in {a} : ...`. Nous n'en avons pas tiré de théorème faux. SANY les rejette.
- **Un théorème d'un module étendu est tenu pour vrai.** tlapm ne contrôle que les preuves du fichier qu'on lui donne.
- **Un fichier de l'utilisateur peut remplacer un module de la bibliothèque.** S'il porte le même nom, comme `TLAPS.tla`, tlapm l'emploie et affiche un avertissement. Il tient pour vrais les théorèmes que ce fichier énonce sans preuve. Le serveur de l'éditeur, avec SANY, n'affiche pas cet avertissement. Les règles `EETrace` et `EEInsert` ne dépendent pas de ce fichier.
- **La variable d'environnement `TLAPM_CACHE` est refusée.** Avec les valeurs `gen` et `use`, elle devait garder les modules déjà lus dans des fichiers `.xtla`. Elle arrête toujours l'amont ; la version décrite affiche un message.

### F.4.3 Ce qu'une exécution ordinaire ne signale pas

Une preuve `OMITTED` ou absente n'est signalée que par les options `--summary` et `--strict`. Les commentaires `(*{_}*)` et `(*{suppress}*)` de l'analyseur par défaut, qui retirent une obligation, donnent maintenant un avertissement. L'obligation compte comme omise.

### F.4.4 Limites des prouveurs et points ouverts

- Les prouveurs SMT ne reçoivent ni certains ensembles de la forme `{e : a \in S, b \in T}`, ni les nombres à partir de 2^62. Zenon, Isabelle et `PTL` n'acceptent pas les nombres supérieurs à 100 000 ; il faut alors employer un prouveur SMT.
- Les prouveurs SMT ne savent rien d'`ENABLED` dans un module instancié ; il faut employer `ExpandENABLED` ou `PTL`.
- `PTL` ne relie pas `a # b` à `a = b`, ni `a = b` à `b = a`. Après `NEW n \in S`, il ne traite plus les étapes suivantes comme toujours vraies.
- Avec SANY, tlapm refuse un fichier qui contient une des formes légales suivantes. L'analyseur par défaut les lit. Le fichier `README.md` du dépôt donne les conditions exactes.
  - Un `INSTANCE` dans un `DEFINE`.
  - Une instance dont un paramètre est un opérateur, comme `I(F(_)) == INSTANCE M`.
  - Dans un `LET`, une instance avec `WITH` d'un module qui contient `ENABLED`, `\cdot`, `WF`, `SF` ou une autre instance avec substitution.
  - Dans un `LET`, le nom `J!T` d'un théorème d'instance de la forme `ASSUME ... PROVE`.
  - Une partie nommée d'une définition d'instance, comme `I!C!1`, qui contient `ENABLED`, `\cdot`, `WF` ou `SF`.
- À l'inverse, l'analyseur par défaut refuse le nom d'une étiquette placée dans le domaine d'une déclaration avec un tuple, comme `\A <<a, b>> \in (lab :: S)`. SANY l'accepte.
- L'analyseur par défaut ne ferme pas les fichiers qu'il lit. Une exécution ordinaire n'en souffre pas ; une longue session de l'éditeur pourrait être touchée.
- Le temps de calcul croît avec le carré du nombre d'instances d'un module qui étend de grands modules : 0,8 seconde pour une instance, 11,4 secondes pour six et 143 secondes pour vingt, dans un essai sans prouveurs.
- Une règle acceptée juste avant la fin de son délai est comptée comme prouvée, et aussi signalée comme un délai dépassé.
- Les énoncés Isabelle ne disent rien des formules mal formées. Aucun théorème faux n'en a été tiré.

**Conséquence pratique.** Un message d'erreur de la section F.4.1 demande presque toujours de changer un nom. Des noms distincts entre modules étendus ensemble évitent la plupart de ces refus, et la plupart des défauts des sections F.1 et F.2. Pour une preuve définitive, la section 18.5 donne les autres précautions, dont l'emploi des deux analyseurs.
