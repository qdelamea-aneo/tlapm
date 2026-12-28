#!/usr/bin/env python3
"""Figures 18 a 26 (parties III et IV).  Usage : python3 figures_partie3_4.py   (ecrit les SVG dans le dossier courant)"""
from dessin import *

def cadre(f, x, y, w, h, fill, titre): f.rect(x, y, w, h, fill, EDGE[fill], 1.4, rx=6); f.text(x + 16, y + 24, titre, 15, "start", bold=True)

# 10.1 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 580, "Le trajet d'une étape de preuve dans tlapm")
X, W = 30, 270
steps = [(20, ['Fichier .tla', 'le texte de la spécification'], ''),
         (100, ['Analyse', 'un arbre remplace le texte'], 'src/sany, src/pars'),
         (180, ['Élaboration du module', 'EXTENDS et INSTANCE développés'], 'src/module'),
         (260, ['Obligations', 'une par étape, une par fait cité'], 'src/proof'),
         (340, ['Préparation', 'choix du prouveur, définitions'], 'src/backend')]
for i, (y, l, d) in enumerate(steps):
    f.box(X, y, W, 56, l)
    if i: f.poly([(X + W / 2, y - 24), (X + W / 2, y - 2)])
    f.text(X + W + 14, y + 33, d, 13, "start", SOFT, mono=True)
f.poly([(X + W / 2, 396), (X + W / 2, 428)])
f.box(X, 430, W, 100, ['Règle pour \\EE', 'traduction, recherche,', 'vérificateur', '`src/expr/temporal_quantifiers'], thick=True)
for y, l in ((180, ['LS4', 'logique temporelle : src/frontend']), (260, ['Solveurs SMT', 'src/frontend, src/encode, src/type']),
             (340, ['Zenon', 'premier ordre : src/frontend, src/backend']), (420, ['Isabelle', 'premier ordre : src/frontend, src/backend'])):
    f.box(500, y, 330, 56, l); f.poly([(470, y + 28), (498, y + 28)]); f.poly([(830, y + 28), (854, y + 28)], arrow=False)
f.poly([(X + W, 380), (470, 380)], arrow=False); f.poly([(470, 208), (470, 448)], arrow=False)
f.box(500, 20, 330, 76, ['Verdict et empreinte', 'prouvé, échec ou trivial ;', 'résultat gardé dans un fichier : src/backend'])
f.poly([(X + W, 500), (854, 500), (854, 58), (832, 58)])
f.text(30, 562, "Cadre épais : la partie ajoutée pour \\EE. Les autres cadres existaient avant ce travail.", 13, "start", SOFT)
f.save('fig18-voyage.svg')

# 10.2 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 440, "Le contexte affiché et le contexte réel d'une obligation")
f.text(180, 26, 'Ce que tlapm affiche', 15, bold=True)
f.text(620, 26, "Ce que contient l'obligation : 48 entrées", 15, bold=True)
f.rect(20, 42, 320, 172, WHITE, EDGE[WHITE], 1.4, rx=6)
for i, t in enumerate(['NEW VARIABLE x', 'NEW VARIABLE last', '<1>2', 'HistoryExists', 'EEElim']):
    f.text(38, 70 + i * 30, t, 14, "start", mono=True)
y = 42
for l, c, k in ((['2 déclarations de variables', 'x, last'], NEUTRAL, 'affiché'),
                (['3 faits utilisables, marqués « prouvé »', '<1>2, HistoryExists, EEElim'], PROVED, 'affiché'),
                (['3 hypothèses masquées', "Low(last)!Spec deux fois, et TRUE"], TRUSTED, 'masqué'),
                (['10 faits masqués, marqués « prouvé »', 'théorèmes et étapes que le BY ne cite pas'], PROVED, 'masqué'),
                (['30 définitions', 'Low, High, H!History, secretBar, WF...'], NEUTRAL, 'masqué')):
    f.box(430, y, 350, 56, l, c, dash=(k == 'masqué')); f.text(866, y + 33, k, 13, "end", SOFT); y += 66
f.poly([(342, 70), (428, 70)]); f.poly([(342, 165), (384, 165), (384, 136), (428, 136)])
for i, t in enumerate(("Une condition d'une règle peut dépendre", "d'une hypothèse masquée : le vérificateur", "reçoit donc toutes les hypothèses.")):
    f.text(180, 262 + 19 * i, t, 13, fill=SOFT)
f.legend2(20, 420, (0,), ((TRUSTED, "supposé, pour le seul comportement étudié"), (NEUTRAL, "ni l'un ni l'autre")))
f.save('fig19-contexte.svg')

# 11.1 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 310, "Traduction, recherche, vérificateur")
f.box(20, 60, 150, 90, ['Obligation', 'de tlapm', 'avec ses marques'])
f.box(220, 60, 170, 90, ['Traduction', 'ee_translate.ml', '581 lignes'], TRUSTED)
f.box(450, 20, 170, 80, ['Recherche', 'ee_search.ml', '253 lignes'], FREE)
f.box(450, 150, 170, 90, ['Vérificateur', 'ee_checker.ml', '1 137 lignes'], PROVED)
f.box(690, 60, 180, 60, ['Refusé', "message d'explication"]); f.box(690, 165, 180, 60, ['Accepté', "l'obligation est prouvée"])
f.poly([(170, 105), (218, 105)]); f.poly([(390, 85), (420, 85), (420, 60), (448, 60)]); f.poly([(390, 125), (420, 125), (420, 195), (448, 195)])
f.poly([(535, 100), (535, 148)]); f.text(545, 129, 'certificat', 13, "start", SOFT)
f.poly([(620, 195), (688, 195)]); f.text(658, 187, 'oui', 13, fill=SOFT)
f.poly([(620, 170), (650, 170), (650, 90), (688, 90)]); f.text(658, 140, 'non', 13, "start", SOFT)
f.text(305, 172, 'obligation du vérificateur', 13, fill=SOFT)
f.legend2(20, 286)
f.save('fig20-verificateur.svg')

# 11.2 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 330, "Une variable est désignée par le nombre de déclarations qui la suivent")
cols = [('x', 330), ('last', 420), ('h', 510), ('shown', 600), ('secret', 690)]
f.text(20, 40, 'Ordre des déclarations', 14, "start", bold=True)
for n, x in cols: f.rect(x - 41, 18, 82, 34, WHITE, EDGE[WHITE], 1.4); f.text(x, 40, n, 14, mono=True)
for r, (lab, names, msg) in enumerate((('dans le contexte', 'x last', 'x est TVar 1'), ('dans le but, sous \\EE shown, secret', 'x last shown secret', 'x est TVar 3'),
                                       ('dans <1>2, sous NEW VARIABLE h', 'x last h', 'x est TVar 2'), ('dans <1>2, sous \\EE shown, secret', 'x last h shown secret', 'x est TVar 4'))):
    y = 100 + r * 52; f.text(20, y + 5, lab, 13, "start"); names = names.split()
    for nm, x in cols:
        if nm in names:
            v = nm == 'x'
            f.rect(x - 24, y - 17, 48, 34, VIS if v else NEUTRAL, "#3b6ea5" if v else EDGE[NEUTRAL], 1.4)
            f.text(x, y + 5, str(len(names) - 1 - names.index(nm)), 15, mono=True, bold=v)
    f.text(752, y + 5, msg, 13, "start", SOFT)
f.text(20, 310, 'Le numéro 0 désigne toujours la dernière variable déclarée.', 13, "start", SOFT)
f.save('fig21-numeros.svg')

# 12.1 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 290, "La prémisse connue pour un seul état suivant")
f.text(210, 28, "Ce que l'étape <1>1 établit", 15, bold=True); f.text(660, 28, 'Ce que ENABLED demande', 15, bold=True)
f.poly([(440, 14), (440, 274)], arrow=False, dash="5 4")
for ox in (20, 470): f.box(ox, 130, 150, 56, ['état courant', 'x = 0'])
f.box(230, 130, 170, 56, ['état suivant réel', "x' = 1, donc c = 1"], PROVED); f.poly([(170, 158), (228, 158)])
f.text(210, 222, "Ici (x' # c) => FALSE est vraie.", 13, fill=SOFT); f.text(210, 241, "L'hypothèse c \\in {x'} porte sur ce pas.", 13, fill=SOFT)
for y, a, b, c in ((50, "x' = 1", 'prémisse vraie', PROVED), (130, "x' = 5", 'prémisse fausse', WRONG), (210, "x' = 7", 'prémisse fausse', WRONG)):
    f.box(700, y, 160, 56, [a, b], c); f.poly([(620, 158), (660, 158), (660, y + 28), (698, y + 28)])
f.save('fig22-enabledrules.svg')

# 13.1 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 350, "Le noyau d'Isabelle")
f.box(20, 40, 220, 70, ['Texte de la théorie', 'définitions, énoncés, preuves']); f.box(20, 150, 220, 90, ['Automatismes', 'simp, blast, auto, metis', 'recherche de preuves'], FREE)
f.box(310, 60, 260, 100, ['Noyau', 'quelques règles de déduction,', 'seules à construire une valeur', 'du type « théorème »'], TRUSTED, size=15)
f.box(310, 194, 260, 78, ['Axiome ou oracle', 'ajout sans preuve ;', "seul l'oracle laisse une trace"], WRONG)
f.box(670, 60, 190, 70, ['Théorème', 'réutilisable ailleurs']); f.box(670, 190, 190, 76, ['Contrôle final', 'aucun oracle, sinon la', 'construction échoue'])
f.poly([(240, 75), (308, 75)]); f.poly([(130, 110), (130, 148)]); f.poly([(240, 195), (275, 195), (275, 130), (308, 130)])
f.poly([(570, 95), (668, 95)]); f.poly([(570, 233), (620, 233), (620, 115), (668, 115)], dash="5 4"); f.poly([(765, 130), (765, 188)])
f.text(20, 302, "Une erreur dans un automatisme fait échouer une preuve ; elle ne produit pas un théorème faux.", 13, "start", SOFT)
f.legend2(20, 334, (1, 2), ((WRONG, "ajout sans preuve"),))
f.save('fig23-noyau.svg')

# 15.1 ------------------------------------------------------------------------------------------------------------
f = Fig(880, 350, "Syntaxe et sens"); G = "#3c7a37"
cadre(f, 20, 20, 840, 140, WHITE, 'Syntaxe : des arbres finis'); f.rect(20, 200, 840, 130, WHITE, EDGE[WHITE], 1.4, rx=6)
f.text(450, 224, 'Sens : des fonctions sur les comportements', 15, bold=True)
f.box(50, 66, 210, 70, ['Obligation', "liste d'arbres et but"]); f.box(340, 66, 220, 70, ['Programme check', 'calcule sur les arbres']); f.box(650, 66, 180, 70, ['Réponse', 'oui ou non'])
f.poly([(260, 101), (338, 101)]); f.poly([(560, 101), (648, 101)])
f.box(50, 246, 210, 62, ['Formules', 'comportement ⇒ booléen']); f.box(650, 246, 180, 62, ['Obligation vraie', 'dans tout comportement'])
f.poly([(155, 136), (155, 244)]); f.text(167, 184, 'eval, holds', 14, "start")
f.poly([(740, 136), (740, 244)], stroke=G, sw=2.4); f.text(728, 184, 'checker_sound : si « oui », alors vraie', 14, "end", G, bold=True)
f.poly([(260, 277), (648, 277)], dash="5 4"); f.text(450, 268, "ce que l'on veut savoir", 13, fill=SOFT)
f.save('fig24-deux-niveaux.svg')

# 16.1 ------------------------------------------------------------------------------------------------------------
f = Fig(930, 400, "Un arbre de preuve et ses obligations")
f.text(225, 26, 'Arbre de preuve', 15, bold=True); f.text(650, 26, 'Obligation : faits et hypothèses reçus', 15, bold=True)
f.box(110, 42, 230, 44, ['THEOREM Implements']); f.poly([(60, 64), (110, 64)], arrow=False); f.poly([(60, 64), (60, 354)], arrow=False)
y = 108
for n, t, o in (('<1>1', 'SUFFICES ... BY EEElim', 'prouvé : <1>1'),
                ('<1>2', 'SUFFICES ... BY HistoryExists, EEElim', 'supposé : Low!Spec ; prouvés : <1>2, HistoryExists'),
                ('<1>3', '\\EE p : ... BY <1>1, ProphecyExists, PTL', 'supposés : Low!Spec, History ; prouvé : ProphecyExists'),
                ('...', '', ''), ('QED', 'BY <1>6, EEIntro', 'supposés : ceux de <1>1 à <1>5 ; prouvé : <1>6')):
    if not t: f.text(270, y + 22, '...', 16, fill=SOFT); y += 42; continue
    f.poly([(60, y + 24), (88, y + 24)]); f.rect(90, y, 360, 48, NEUTRAL, EDGE[NEUTRAL], 1.4, rx=6)
    f.text(104, y + 20, n, 13, "start", mono=True, bold=True); f.text(104, y + 38, t, 13, "start", mono=True)
    f.poly([(450, y + 24), (480, y + 24)]); f.rect(482, y, 400, 48, WHITE, EDGE[WHITE], 1.4, rx=6); f.text(494, y + 29, o, 13, "start"); y += 60
f.poly([(882, 354), (912, 354), (912, 132), (884, 132)], stroke=EDGE[PROVED], sw=2)
f.text(900, 306, "les étapes suivantes justifient la marque de <1>1", 13, "end", EDGE[PROVED])
f.save('fig25-arbre.svg')

# 16.4 ------------------------------------------------------------------------------------------------------------
f = Fig(900, 600, "De l'étape écrite au théorème vrai")
f.text(190, 26, 'Ce que l\'on a', 15, bold=True); f.text(640, 26, 'Ce qui permet de passer au suivant', 15, bold=True)
etats = [["Étape de preuve", "texte dans un fichier .tla"], ["Obligation du vérificateur", "des arbres : hypothèses, faits, but"], ["Réponse « oui »", "calculée par ee_checker.ml"],
         ["Obligation vraie", "pour le sens donné aux arbres"], ["Obligation acceptée", "au sens du modèle des preuves"], ["Théorème vrai", "dans tout comportement"]]
liens = [(TRUSTED, "Lecture, EXTENDS et INSTANCE, définitions, traduction", "programmes non prouvés ; la traduction est testée"),
         (TRUSTED, "Exécution du vérificateur", "traduction d'Isabelle vers OCaml, compilateur OCaml"),
         (PROVED, "checker_sound", "hypothèse : les marques sont justes"),
         (PROVED, "checker_obligation_accepted", "hypothèse : la traduction est fidèle (premier lien)"),
         (PROVED, "module_sound", "hypothèse : les autres obligations sont acceptées aussi")]
for i, l in enumerate(etats):
    y = 42 + i * 90; f.box(40, y, 300, 56, l)
    if i < 5:
        c, a, b = liens[i]; f.poly([(190, y + 56), (190, y + 88)], stroke=EDGE[c], sw=2.4)
        f.box(400, y + 46, 480, 52, [a, b], c); f.poly([(400, y + 72), (194, y + 72)], arrow=False, dash="4 4")
f.legend2(400, 566, (0, 1))
f.save('fig26-chaine.svg')
