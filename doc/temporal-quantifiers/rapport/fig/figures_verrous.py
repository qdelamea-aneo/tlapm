#!/usr/bin/env python3
"""Figure 13 (section 7.6).  Usage : python3 figures_verrous.py   (ecrit le SVG dans le dossier courant)"""
from dessin import *
from verrous import *

f = Fig(880, 372, "Le comportement de Lock que la variante LockHSBad ne permet plus")
A = ["l0", "l1", "cs", "l2"]; B = ["l0", "l1", "inséré", "inséré", "cs"]
haut = suivre(L0, lock, A); bas = suivre(H0, lockhs(True), B)
assert not any(i == 2 for _, i, _ in lockhs(True)(bas[-1]))        # le processus 2 est arrete ...
suite = suivre(H0, lockhs(False), B + ["l2"])                      # ... alors que LockHS lui permet ce pas
assert suite[:-1] == bas and [b for b, _, _ in suite if b in haut] and suite[-1][0] == haut[-1]
CW, LW = 100, 92
f.text(20, 24, "Lock : le processus 2 prend le verrou, puis le rend", 15, "start", bold=True)
g = grid(f, 20, 36, [("pc[2]", "v", [p[1] for p, _ in haut]), ("lock", "v", [l for _, l in haut])], cw=CW, lw=LW, cols=[0, 1, 2, 5, 6])
for (a, b), n in zip([(0, 1), (1, 2), (2, 5), (5, 6)], A):         # noms des pas, sous des colonnes espacees
    x1, x2 = 20 + LW + a * CW + 46, 20 + LW + b * CW + 46
    f.line(x1 + 6, 105, x2 - 6, 105, SOFT, 1.3, arrow=True); f.text((x1 + x2) / 2, 121, n, 13, fill=SOFT)
f.text(20, 158, "LockHSBad : le même début, avec h_turn et s", 15, "start", bold=True)
S = lambda s: "top" if s is None else s[1]
g = grid(f, 20, 174, [("pc[2]", "v", [b[0][1] for b, _, _ in bas]), ("lock", "v", [b[1] for b, _, _ in bas]),
                      ("h_turn", "a", [h for _, h, _ in bas]), ("s", "a", [S(s) for _, _, s in bas])], cw=CW, lw=LW, inserted=(3, 4), steps=B)
x = 20 + LW + 6 * CW
f.rect(x, 174, CW - 8, 114, "#ffffff", BAD, 2, "5 3")
f.text(x + 46, 226, "aucun pas", 13, fill=BAD, bold=True); f.text(x + 46, 244, "l2 permis", 13, fill=BAD, bold=True)
f.text(x - 4, 313, "exige h_turn = 2", 13, fill=BAD)
f.line(x - CW + 52, 297, x + 40, 297, BAD, 1.3, "4 3", True)
f.legend(20, 352, "va", [("5 3", "état ajouté par s")])
f.save("fig13-verrou.svg")
