#!/usr/bin/env python3
"""Figures 27 et 28 (partie V).  Usage : python3 figures_partie5.py   (ecrit les SVG dans le dossier courant)"""
from dessin import *

# 17 --------------------------------------------------------------------------------------------------------------
# lignes de fichiers .ml, commentaires compris (wc -l) ; les 2 623 lignes viennent du rapport de fusion ; 801 et 1 137 : version decrite, 7c583da4
f = Fig(880, 372, "La taille du code qu'il faut croire")
X, S = 40, 800 / 52415
def barre(y, titre, parts):
    f.text(X, y, titre, 14, "start", bold=True); x = X
    for n, c, _ in parts:
        w = max(3, n * S); f.rect(round(x, 1), y + 10, round(w, 1), 30, c, EDGE[c], 1.4, rx=2); x += w + 2
    return x
barre(34, "Le reste de tlapm, commun à toutes les preuves", [(52415, TRUSTED, '')])
f.text(X + 400, 64, "52 415 lignes", 14)
x = barre(122, "Les règles de \\EE, première version (écrite à la main)", [(2623, TRUSTED, '')])
f.text(x + 10, 152, "2 623 lignes, justifiées par des arguments sur papier", 14, "start")
x = barre(210, "Les règles de \\EE, version décrite", [(801, TRUSTED, ''), (1137, PROVED, '')])
f.text(x + 10, 240, "801 lignes à croire, et 1 137 lignes engendrées à partir d'une preuve", 14, "start")
f.text(X, 292, "Les trois barres ont la même échelle. Les prouveurs, SANY et les outils d'Isabelle ne sont pas représentés.", 13, "start", SOFT)
f.legend2(X, 336, (1, 0))
f.save('fig27-taille-a-croire.svg')

# 18 --------------------------------------------------------------------------------------------------------------
# Une ligne par recherche : (nom, code commun sans origine relevee, code commun : amont, code commun : ce travail, regles de \\EE).
# Les lignes 1 a 7 viennent du rapport d'exploration, les suivantes du tableau 3.1 de defauts.md.
R = [("Relecture des premières corrections", 4, 0, 0, 0), ("Campagne 1", 3, 0, 0, 1), ("Exemples avec \\EE", 0, 0, 0, 1),
     ("Campagne 2", 7, 0, 0, 0), ("Campagne 3", 5, 0, 0, 0), ("Relecture après la campagne 3", 3, 0, 0, 0),
     ("Relecture de tout le code", 7, 0, 0, 0),
     ("Campagne 4 (2cd28190)", 0, 10, 1, 0), ("Campagne 5", 0, 20, 2, 0), ("Exemples publiés", 0, 1, 1, 0),
     ("Empreintes", 0, 3, 1, 0), ("Trois audits (33283c5c)", 0, 3, 3, 0), ("Parties nommées", 0, 4, 0, 0),
     ("Traitement des noms, 1re version", 0, 1, 3, 0), ("Réunion des corrections, audit", 0, 5, 2, 0), ("Traitement des noms, 2e version", 0, 1, 3, 0),
     ("Traitement des noms, 3e version", 0, 0, 0, 0), ("Réunion des corrections, relecture", 0, 1, 1, 0), ("Corrections réunies (0de92468)", 0, 4, 1, 0),
     ("Dernières corrections", 0, 0, 1, 0)]
SANS, AMONT, NOUS, REGLES = "#c9d0d8", "#2a78d6", "#eb6834", "#8a1c5b"
H, Y0 = 31, 48; BAS = Y0 + len(R) * H
f = Fig(880, BAS + 92, "Défauts trouvés à chaque recherche, selon leur origine")
X, U = 290, 25
for i in range(0, 23, 2):
    f.line(X + i * U, 40, X + i * U, BAS, "#e3e6ea", 1); f.text(X + i * U, 30, str(i), 13, fill=SOFT)
for k, (nom, s, a, n, r) in enumerate(R):
    y = Y0 + k * H
    f.text(X - 12, y + 16, nom, 14, "end"); x = X
    for v, col in ((s, SANS), (a, AMONT), (n, NOUS), (r, REGLES)):
        if v:
            f.rect(x, y, v * U - 2, 22, col, col, 0, rx=2)
            f.text(x + v * U / 2 - 1, y + 16, str(v), 13, fill="#ffffff" if col in (AMONT, REGLES) else INK, bold=True); x += v * U
    if not s + a + n + r: f.text(X + 6, y + 16, "0", 13, "start", INK, bold=True)
S7 = Y0 + 7 * H - 4
f.line(20, S7, 860, S7, SOFT, 1.2, "5 4")
f.text(860, S7 - 7, "au-dessous : vérificateur prouvé", 13, "end", SOFT)
for x, y, col, t in ((20, BAS + 34, AMONT, "code commun : la cause existe en amont"), (450, BAS + 34, NOUS, "code commun : la cause vient de ce travail"),
                     (20, BAS + 66, SANS, "code commun : origine non relevée par ligne"), (450, BAS + 66, REGLES, "règles de \\EE (première version)")):
    f.rect(x, y - 13, 20, 16, col, col, 0); f.text(x + 28, y, t, 13, "start", SOFT)
f.save('fig28-campagnes.svg')
tot = [sum(l[j] for l in R) for j in range(1, 5)]
print("figure 28 :", len(R), "lignes ; totaux", tot, "=", sum(tot))
