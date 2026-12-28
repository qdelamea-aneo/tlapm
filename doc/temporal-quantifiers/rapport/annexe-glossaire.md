# Annexe A. Glossaire

Cette annexe rappelle le sens des termes du rapport, avec la section qui les définit. Les termes ordinaires de TLA+ et de TLAPS n'y figurent pas, sauf s'ils ont ici un sens précis. Les notations sont à la fin.

## A.1 Conventions de vocabulaire

Certains mots courants ont un seul sens dans tout le rapport.

| Mot | Sens unique | À ne pas confondre avec |
|---|---|---|
| **pas** | transition entre deux états | étape |
| **étape** | étape d'une preuve, comme `<1>2` | pas |
| **cachée** | se dit d'une variable liée par `\EE` | masqué |
| **masqué** | se dit d'un fait du contexte qui n'est pas donné au prouveur | cachée |
| **fait prouvé** | théorème, étape antérieure ou formule citée que tlapm fait prouver à part, vrai de tout comportement qui satisfait les hypothèses du contexte | hypothèse |
| **hypothèse** | fait supposé, connu pour le seul comportement étudié | fait prouvé |
| **réalisation**, **spécification** | la description détaillée et la description abstraite d'un raffinement | |
| **première version des règles** | les règles de `\EE` écrites à la main, remplacées par le vérificateur prouvé avant `2cd28190` | première version complète |
| **analyseur par défaut** | l'analyseur syntaxique propre à tlapm | SANY |

Le tableau suivant donne les versions de tlapm citées dans le rapport, dans l'ordre du temps. Les dates sont celles de décembre 2026, et les heures sont en temps universel. *Poussé* signifie envoyé au dépôt distant.

| Nom | Commit | Date | Poussé | Rôle dans ce rapport |
|---|---|---|---|---|
| **amont** | `342a7440` | 18 | dépôt officiel | tlapm sans ce travail ; référence des comparaisons |
| **première version complète** | `2cd28190` | 26 | oui, à 8 h 47 | première version avec le vérificateur prouvé et la bibliothèque ; examinée par la campagne 4, et exécutée sur les 75 modules publiés |
| **version du 26 décembre** | `33283c5c` | 26 | oui, à 23 h 39 | prouvait `FALSE` par notre faute (section 18.3) |
| **état de la dernière recherche** | `0de92468` | 27 | non | examiné par la dernière recherche de défauts ; exécuté sur presque tous les modules publiés |
| **version décrite** | `7c583da4` | 28 | oui, à 7 h 02 | celle de ce rapport ; les nombres valent pour elle, sauf mention contraire |

La section D.1 dit où prendre la version décrite. La section E.8 dit sur quelle version chaque mesure a été faite, et cite quelques états intermédiaires.

## A.2 Termes

| Terme | Définition | Section |
|---|---|---|
| Acceptée (obligation) | Dans le modèle des preuves, obligation dont le but est vrai à condition que les marques de son contexte soient justes. | 16.1 |
| Archive of Formal Proofs (AFP) | Recueil relu de théories Isabelle. | 13.4 |
| Atome | Symbole qui remplace une formule pour un prouveur ; seule son identité est connue. | 10.1 |
| Axiome | Énoncé ajouté à une logique sans preuve. | 13.1 |
| Base de confiance | Ensemble des éléments dont une erreur pourrait faire accepter un théorème faux. | 17 |
| Bégaiement (pas de) | Pas qui ne change aucune des variables considérées. | 2.2 |
| Bibliothèque | Ici, les modules `Aux*` de `library/`. | 8.6 |
| But | Formule qu'une obligation demande de prouver. | 10.1 |
| Campagne | Recherche de théorèmes faux menée sur une version figée de tlapm. | 18 |
| Cause (de théorèmes faux) | Un endroit du code et une correction ; plusieurs énoncés faux peuvent en venir. | 18.2 |
| Certificat | Réponse de la recherche : une règle et, s'il y a lieu, des témoins. | 11.2 |
| Comportement | Suite infinie d'états. | 2.1 |
| Contexte | Liste des déclarations, définitions et faits d'une obligation. | 10.1 |
| Corps | La formule `F` de `\EE x : F`. | 2.3 |
| Décharger (une hypothèse) | Pour une instance : retirer l'hypothèse du contexte et l'écrire comme condition du théorème. | 10.6.3 |
| Égaux au bégaiement près | Se dit de deux comportements qui deviennent identiques quand on retire leurs répétitions. | 2.3 |
| Élaborer (un module) | Remplacer chaque nom par un renvoi à ce qu'il désigne, et chaque `INSTANCE` par les définitions et les théorèmes qu'il crée. | 10.6.2 |
| Élimination | Règle qui utilise une formule `\EE x : F` en nommant une variable qui convient. | 3.2 |
| Empreinte | Condensé de 128 bits d'une obligation et des définitions dont elle dépend, clé du fichier des résultats. | 10.4 |
| État 0 | Premier état d'un comportement. | 2.2 |
| État courant | État dans lequel une formule est évaluée. | 10.3 |
| Fermée machine (réalisation) | Réalisation dont les conditions de vivacité n'ajoutent aucune contrainte de sûreté. | 7.4, G.12 |
| Fidèle (traduction) | Traduction qui transmet toutes les hypothèses, ne marque « prouvé » que ce qui l'est et conserve le sens. | 11.3, 16.4 |
| Fonction d'état | Expression sans prime, dont la valeur se calcule dans chaque état. | 3.1 |
| HOL | Logique d'ordre supérieur, celle qu'utilise notre développement en Isabelle. | 13.1 |
| Indépendante de `x` | Se dit d'une formule dont la valeur ne change pas quand on change les valeurs de `x`. | 14.3 |
| INSERT | Principe : on peut insérer après chaque état un nombre choisi de copies, et les compter. | 8.3 |
| Insensible au bégaiement | Se dit d'une formule dont la valeur ne change pas quand on ajoute ou enlève des répétitions. | 2.2 |
| Interne (variable) | Variable d'une spécification que l'énoncé du raffinement cache. | 1.1 |
| Introduction | Règle qui prouve `\EE x : F` à l'aide d'un témoin. | 3.1 |
| Isabelle | Assistant de preuve. Il est un prouveur appelé par tlapm (10.1), et l'outil qui prouve le vérificateur (13.1). | 10.1, 13.1 |
| Leibnizien | Se dit d'un opérateur `F` tel que, dans un même état, `a = b` entraîne `F(a) = F(b)`. `F(a) == a + y` l'est ; `F(a) == ENABLED (a' # a)` ne l'est pas. | 12.2, 18.5 |
| Locale | Ensemble de théories d'Isabelle valables sous des hypothèses communes, comme un module avec `CONSTANT` et `ASSUME`. | 15.3 |
| LS4 | Prouveur de logique temporelle propositionnelle, appelé par `PTL`. | 10.1 |
| Marque | Information attachée à un fait : « prouvé » ou non, « toujours » ou « état courant ». | 10.3 |
| Niveau | Catégorie d'une expression : constante, état, action ou formule temporelle. | 19.1 |
| Noyau | Partie d'Isabelle qui est seule à pouvoir construire un théorème. | 13.1 |
| Obligation de preuve | Énoncé élémentaire produit par tlapm : un contexte et un but. | 10.1 |
| Oracle | Programme externe dont le noyau d'Isabelle accepte la réponse en gardant la trace de son nom. | 13.1 |
| Partie nommée | Expression comme `G!1`, qui désigne une partie d'une définition. | 10.6.4, 18.2 |
| Pragma | Nom du module `TLAPS`, cité dans un `BY` pour choisir la méthode de preuve. | 3.1, 11.1 |
| Première, seconde forme (d'`EEIntro`) | Le témoin est trouvé par comparaison ; ou il est nommé par une hypothèse `[](w = t)`. | 3.4, 3.5 |
| Principe | L'un des six énoncés sur `\EE` et `\AA` que tlapm admet : `EEIntro`, `EEElim`, `AAIntro`, `AAElim`, TRACE et INSERT. | 8 |
| Ralentissement | Comportement obtenu en répétant chaque état un nombre fini de fois. | G.1 |
| Recherche | Programme qui propose un certificat ; une erreur y fait seulement échouer l'étape. | 11.2 |
| Refinement mapping | Fonction qui calcule les variables cachées de la spécification à partir de l'état de la réalisation. | 1.3, 3.1 |
| SANY | Analyseur de la distribution de TLA+, choisi par `--parser sany`. | Partie I |
| Session | Ensemble de théories Isabelle vérifiées ensemble. | 13.2 |
| Témoin | Expression qui donne la valeur de la variable cachée dans chaque état. | 3.1 |
| Terme | Arbre simple, à seize sortes de nœuds, par lequel la traduction représente une formule. | 11.2 |
| Test de théorème faux | Fichier qui contient un théorème faux, que tlapm doit refuser. | 12.5 |
| Théorie | Fichier de définitions, d'énoncés et de preuves d'Isabelle. | 13.2 |
| Traduction | Programme qui transforme une obligation de tlapm en arbres pour le vérificateur. | 11.2 |
| TRACE | Principe : il existe un compteur et un tableau qui contiennent toutes les valeurs successives d'une variable. | 8.2 |
| Triviale (obligation) | Obligation que tlapm établit lui-même, sans prouveur. | 10.2 |
| Utilisable (fait) | Fait donné au prouveur, parce qu'il est cité ou visible. | 10.3 |
| Variable auxiliaire | Variable ajoutée à la réalisation pour les besoins de la preuve. | 1.3 |
| Variable d'historique | Variable auxiliaire calculée à partir du passé. | 4.2 |
| Variable de bégaiement | Compteur auxiliaire qui ajoute des pas. | 6.2 |
| Variable de prophétie | Variable auxiliaire qui s'accorde avec un pas futur. | 5.2 |
| Vérificateur | Programme engendré par Isabelle, qui accepte ou refuse une étape. | 11.2, 15 |
| Visible (variable) | Variable commune à la réalisation et à la spécification, que l'énoncé ne cache pas. | 1.1 |
| ZFC | Théorie des ensembles de Zermelo-Fraenkel avec l'axiome du choix. | 16.2 |

## A.3 Notations

| Notation | Lecture | Section |
|---|---|---|
| σ, ρ, τ | Des comportements. Dans une définition ou une règle sur `\EE`, σ est le comportement donné, ρ le même aux répétitions près, τ le comportement avec la ligne cachée remplie. | 2.3 |
| σₙ | L'état `n` de σ. | G.1 |
| ♮σ | σ privé de ses répétitions. | 2.3 |
| σ ≈ ρ | ♮σ = ♮ρ : σ et ρ sont égaux au bégaiement près. | 14.2, G.1 |
| ρ =ₓ τ, ou `ρ ≃{x} τ` en Isabelle | ρ et τ ont les mêmes valeurs dans chaque état, sauf peut-être pour `x`. | 2.3, 14.2 |
| σ[x := t] | σ, où la valeur de `x` est remplacée dans chaque état par celle de `t`. | G.6 |
| `σ⁺ⁿ` | σ privé de ses `n` premiers états. | 14.1 |
| `σ ⊨ F`, `⊢ F` | σ satisfait `F` ; tout comportement satisfait `F`. | 13.2 |
| `⟦e⟧ ξ σ`, `holds ξ F σ` | La valeur de l'arbre `e` pour σ ; la formule que désigne l'arbre `F` est vraie de σ. | 15.1, 15.2 |
| `⟦ A; B ⟧ ⟹ C` | En Isabelle, si `A` et `B`, alors `C`. | 13.4 |
| (49) | L'équation qui définit `\EE` dans *The Temporal Logic of Actions*. | 2.3 |
| TRACE, INSERT | Les principes ; `Trace(v, c, t)` et `Insert(v, k, s)` sont les formules, `EETrace` et `EEInsert` les pragmas. | 8.2, 8.3 |

Les symboles ordinaires d'Isabelle sont dans le tableau 16 (section 13.2).
