# Produit les figures 1 a 12 et 14 a 17 (partie1.md et partie2.md) ; la figure 13 vient de figures_verrous.py :  python3 figures.py
from dessin import *; from quiz import *
XS = [0, 1, 0, 5, 0, 8]                    # le comportement qui sert d'exemple partout
LS = lasts(XS); low_ok(list(zip(XS, LS)))
INS = insert(XS[:-1]) + [(5, 0)]           # etats apres insertion : (etat d'origine, s)
X2 = [XS[i] for i, _ in INS]; S2 = [s for _, s in INS]; L2 = [LS[i] for i, _ in INS]
H2 = history(X2); P2 = prophecy(X2, 9)
SH = H2; SE = [p if x == 0 and s == 0 else 0 for x, s, p in zip(X2, S2, P2)]
high_ok(list(zip(X2, SH, SE))); low_ok(list(zip(X2, L2)))
COPIES = [k for k in range(1, len(INS)) if INS[k][0] == INS[k - 1][0]]
def act(a, b): return "Show" if a == 0 and b else "Clear" if a and b == 0 else "Choose"

# 1. les deux quiz ------------------------------------------------------------------------------
f = Fig(860, 330, "Un comportement du quiz réalisé et un comportement du quiz spécifié")
n = 7; pos = [1, 2, 4, 5]
f.text(20, 24, "Un comportement de QuizLow (ce que fait la réalisation)", 15, "start", bold=True)
grid(f, 20, 36, [("x", "v", XS[:4]), ("last", "i", LS[:4])], cw=108, cols=pos, steps=["Show", "Clear", "Show"])
f.text(20, 164, "Un comportement de QuizHigh qui montre les mêmes nombres", 15, "start", bold=True)
g = grid(f, 20, 176, [("x", "v", X2[:6]), ("shown", "h", [fmt(a) for a in SH[:6]]), ("secret", "h", SE[:6])], cw=108,
     steps=["Choose", "Show", "Clear", "Choose", "Show"])
f.legend(94, 318, "vih")
f.save("fig1-deux-quiz.svg")

# 2a. \E et \EE -----------------------------------------------------------------------------------
f = Fig(760, 262, "Une valeur pour tout le comportement, ou une valeur par état")
f.text(20, 24, r"\E c : [](y =< c)", 15, "start", mono=True, bold=True); f.text(400, 24, r"\EE v : [](v = 2 * y)", 15, "start", mono=True, bold=True)
f.text(20, 46, "une seule valeur pour tous les états", 13, "start", SOFT); f.text(400, 46, "une valeur dans chaque état", 13, "start", SOFT)
Y = [0, 1, 1, 3]; hd = ["état 0", "état 1", "état 2", "état 3"]
grid(f, 10, 62, [("y", "v", Y), ("c", "n", [3] * 4)], cw=68, lw=40, head=hd, merge=("c",))
grid(f, 390, 62, [("y", "v", Y), ("v", "h", [2 * y for y in Y])], cw=68, lw=40, head=hd)
f.text(50, 170, "La valeur 3 convient à la fois", 13, "start"); f.text(50, 188, "pour les quatre états.", 13, "start")
f.text(430, 170, "La ligne v est une suite de valeurs :", 13, "start"); f.text(430, 188, "0, 2, 2, 6.", 13, "start")
f.legend(50, 240, "vbn")
f.save("fig2-valeur-par-etat.svg")

# 2b. la definition naive echoue ---------------------------------------------------------------------
f = Fig(800, 270, "Avec la définition naïve, le pas Choose n'a pas de place")
f.text(20, 24, "Comportement donné, trois états", 15, "start", bold=True)
g = grid(f, 20, 34, [("x", "v", [0, 1, 0])], cw=150, head=["état 0", "état 1", "état 2"])
f.text(20, 124, "Ligne secret à remplir sans ajouter d'état", 15, "start", bold=True)
g = grid(f, 20, 134, [("x", "v", [0, 1, 0]), ("secret", "h", ["0 et 1 ?", 0, 0])], cw=150, bad={("secret", 0)})
f.text(560, 150, "Init exige secret = 0 dans l'état 0.", 13, "start"); f.text(560, 170, "Show, premier pas, exige", 13, "start")
f.text(560, 188, "secret = 1 dans l'état 0.", 13, "start"); f.text(560, 212, "Aucune valeur ne convient.", 13, "start", BAD, bold=True)
f.legend(94, 256, "vh")
f.save("fig3-definition-naive.svg")

# 2c. equation 49 ------------------------------------------------------------------------------------
f = Fig(860, 392, "Les trois comportements de l'équation (49)")
def lab(y, t, u): f.text(20, y, t, 16, "start", bold=True); f.text(44, y, u, 13, "start", SOFT)
lab(24, "σ", "le comportement dont on parle ; la ligne secret y est quelconque")
g1 = grid(f, 20, 34, [("x", "v", [0, 1, 0]), ("secret", "h", [7, 7, 7])], cw=120, cols=[0.5, 2, 3])
A_ = KIND["a"][1]
f.path("M 590 64 C 640 64 640 182 594 182", A_, 1.8, None, True); f.path("M 590 194 C 640 194 640 300 594 300", A_, 1.8, None, True)
g1_b = g1["bot"]
lab(140, "ρ", "des états sont répétés (bégaiement) ; aucune valeur ne change")
g2 = grid(f, 20, 152, [("x", "v", [0, 0, 1, 0]), ("secret", "h", [7, 7, 7, 7])], cw=120, inserted=[1])
lab(258, "τ", "seule la ligne secret change")
g3 = grid(f, 20, 270, [("x", "v", [0, 0, 1, 0]), ("secret", "h", [0, 1, 0, 0])], cw=120,
          steps=["Choose", "Show", "Clear"])
high_ok([(0, fs(), 0), (0, fs(), 1), (1, fs({1}), 0), (0, fs({1}), 0)])
f.text(640, 116, "égaux au bégaiement près", 13, "start"); f.text(640, 134, "(ligne 1 de la définition)", 13, "start", SOFT)
f.text(640, 240, "égaux sauf pour secret", 13, "start"); f.text(640, 258, "(ligne 2)", 13, "start", SOFT)
f.text(640, 334, "τ satisfait F, la formule", 13, "start"); f.text(640, 352, "placée sous \\EE (ligne 3)", 13, "start")
f.legend(94, 380, "vh", [("5 3", "état répété")])
f.save("fig4-equation-49.svg")

# 3a. elimination ------------------------------------------------------------------------------------
f = Fig(820, 300, "Le chemin d'une élimination")
def box(x, y, w, h, l1, l2, fill="#fff", st=LINE):
    f.rect(x, y, w, h, fill, st, 1.5, rx=6); f.text(x + w / 2, y + 24, l1, 14, bold=True); f.text(x + w / 2, y + 44, l2, 13, fill=SOFT)
box(30, 60, 190, 60, "σ", "le comportement donné", VIS, KIND["v"][1])
box(315, 60, 190, 60, "ρ", "états répétés", "#fff")
box(600, 60, 190, 60, "τ", "autres valeurs pour x", HID, KIND["h"][1])
f.line(222, 90, 311, 90, INK, arrow=True); f.line(507, 90, 596, 90, INK, arrow=True)
f.text(410, 28, r"Le fait \EE x : F(x) fournit ρ et τ ; F(x) est vrai de τ", 14)
f.text(695, 146, "lemme : F(x) => G", 14, mono=True); f.text(695, 166, "donc G est vrai de τ", 13, fill=SOFT)
f.path("M 695 180 L 695 214 L 125 214 L 125 128", KIND["a"][1], 2, None, True)
f.text(410, 204, "retour : G doit rester vrai", 14, fill=KIND["a"][1])
f.text(250, 240, "1. quand on change les valeurs de x", 13); f.text(570, 240, "2. quand on ajoute ou enlève des répétitions", 13)
f.text(250, 260, "condition : x n'est pas dans G", 13, fill=SOFT); f.text(570, 260, "condition : G est insensible au bégaiement", 13, fill=SOFT)
f.text(410, 288, "Les hypothèses du contexte font le chemin inverse, de σ vers τ, sous les deux mêmes conditions.", 13, fill=SOFT)
f.save("fig6-elimination.svg")

# 3b. contre-exemple a l'elimination vers une action --------------------------------------------------
f = Fig(800, 250, "La formule y' = y change de valeur quand on insère un pas")
f.text(20, 24, "σ : le premier pas change y", 15, "start", bold=True)
grid(f, 10, 36, [("y", "v", [0, 1, 1])], cw=90, lw=40, steps=["y' # y", "y' = y"])
f.text(400, 24, "τ : le premier pas est le pas inséré", 15, "start", bold=True)
grid(f, 390, 36, [("y", "v", [0, 0, 1, 1]), ("x", "h", [0, 1, 1, 1])], cw=84, lw=40, inserted=[1], steps=["y' = y", "y' # y", "y' = y"])
f.text(50, 172, "y' = y est fausse de σ", 14, "start", BAD, bold=True); f.text(430, 172, "y' = y est vraie de τ", 14, "start", KIND["h"][1], bold=True)
f.text(50, 206, "La valeur d'une formule d'action ne dépend que du premier pas du comportement.", 13, "start", SOFT)
f.legend(50, 238, "vb", [("5 3", "état répété")])
f.save("fig7-contre-exemple-action.svg")

# 4a. deux passes, un etat ----------------------------------------------------------------------------
f = Fig(850, 300, "Deux passés différents, un même état de la réalisation")
for k, (yy, xs, name) in enumerate([(14, [0, 1, 0, 5], "Premier comportement : 1, puis 5"), (150, [0, 4, 0, 5], "Second comportement : 4, puis 5")]):
    f.text(20, yy + 14, name, 15, "start", bold=True); h = history(xs)
    low_ok(list(zip(xs, lasts(xs))))
    grid(f, 20, yy + 24, [("x", "v", xs), ("last", "i", lasts(xs)), ("shown", "h", [fmt(a) for a in h])], cw=100,
         bad={("shown", 3)})
f.path("M 500 68 C 545 68 545 184 500 204", INK, 1.5, "4 3")
f.text(552, 122, "même état : x = 5, last = 5", 14, "start"); f.text(552, 144, "mais shown doit valoir", 14, "start")
f.text(552, 164, "{1,5} en haut, {4,5} en bas", 14, "start", BAD, bold=True)
f.legend(94, 286, "vih")
f.save("fig8-deux-passes.svg")

# 4b. calcul de h -------------------------------------------------------------------------------------
f = Fig(860, 230, "L'historique se calcule de gauche à droite")
n = 6; h = history(XS); c = KIND["a"][1]
g = grid(f, 20, 14, [("x", "v", XS), ("h", "a", [fmt(a) for a in h])], cw=124, ce=82, rh=70, ch=32, head=[f"état {i}" for i in range(n)])
for i in range(n - 1):
    X, T_ = g["X"], g["top"]
    f.line(X(i) + 84, T_ + 70 + 16, X(i + 1) - 3, T_ + 70 + 16, c, 2, arrow=True)
    f.line(X(i) + 60, T_ + 34, X(i + 1) + 6, T_ + 66, SOFT, 1.5, arrow=True)
    f.line(X(i + 1) + 41, T_ + 34, X(i + 1) + 41, T_ + 66, SOFT, 1.5, arrow=True)
f.text(94, 178, "Chaque valeur de h dépend de la valeur précédente de h et des deux valeurs voisines de x.", 13, "start", SOFT)
f.legend(94, 212, "va")
f.save("fig9-historique.svg")

# 5. la prophetie ---------------------------------------------------------------------------------------
f = Fig(800, 270, "La prédiction se lit dans la suite du comportement")
p = prophecy(XS, 9); sb = [q if x == 0 else 0 for x, q in zip(XS, p)]
g = grid(f, 20, 44, [("x", "v", XS), ("p", "a", p), ("secret", "h", sb)], cw=108, rh=40, head=[f"état {i}" for i in range(6)],
         steps=["Show", "Clear", "Show", "Clear", "Show"])
c = KIND["a"][1]
for tgt, src in [(1, [0]), (3, [1, 2]), (5, [3, 4])]:
    a, b = g["X"](src[-1]), g["X"](tgt)
    f.path(f"M {b + 30} {g['top'] + 35} L {b - 4 + 12} {g['top'] + 39} L {a + 100} {g['top'] + 54}".replace(f" L {b - 4 + 12} {g['top'] + 39}", ""), c, 2, None, True)
f.text(94, 230, "Dans l'état 5, p vaut 9 : le comportement dessiné s'arrête, aucun pas ne le contredit.", 13, "start", SOFT)
f.legend(94, 258, "vah")
f.save("fig10-prophetie.svg")

# 6. le begaiement --------------------------------------------------------------------------------------
f = Fig(910, 330, "Un pas inséré chaque fois que le tableau devient vide")
xs = XS[:4]; ins = insert(xs); x2 = [xs[i] for i, _ in ins]; s2 = [s for _, s in ins]
pr = [x == 0 and s == 0 for x, s in zip(x2, s2)]
def pret_ok(b):
    assert b[0] == (0, False)
    for (x, a), (y, c) in zip(b, b[1:]):
        assert (x == 0 == y and not a and c) or (x == 0 and a and y > 0 and not c) or (x and y == 0 and not c)
pret_ok(list(zip(x2, pr)))
f.text(20, 24, "Avant", 15, "start", bold=True)
grid(f, 20, 34, [("x", "v", xs)], cw=108, cols=[0.5, 2, 3.5, 5], steps=["Show", "Clear", "Show"])
f.text(20, 126, "Après l'insertion", 15, "start", bold=True)
g = grid(f, 20, 136, [("x", "v", x2), ("s", "a", s2), ("pret", "h", ["TRUE" if q else "FALSE" for q in pr])], cw=108, rh=36,
         inserted=[1, 4], steps=["Prepare", "Show", "Clear", "Prepare", "Show"])
f.text(94, 288, "s décroît seulement pendant un pas inséré ; x ne change que si s = 0.", 13, "start", SOFT)
f.legend(94, 318, "vah", [("5 3", "état répété")])
f.save("fig11-begaiement.svg")

# 7. les trois ensemble ----------------------------------------------------------------------------------
f = Fig(900, 400, "Les trois variables auxiliaires et les deux variables cachées")
rows = [("x", "v", X2), ("last", "i", L2), ("h", "a", [fmt(a) for a in H2]), ("p", "a", P2), ("s", "a", S2),
        ("shown", "h", [fmt(a) for a in SH]), ("secret", "h", SE)]
g = grid(f, 10, 14, rows, cw=88, rh=38, lw=72, inserted=COPIES, head=[str(i) for i in range(len(X2))],
         steps=[act(a, b) for a, b in zip(X2, X2[1:])])
for k in (2, 5): f.line(14, g["top"] + 38 * k - 3, 876, g["top"] + 38 * k - 3, LINE, 1)
f.legend(82, 366, "vi"); f.legend(82, 390, "ah", [("5 3", "état répété")])
f.save("fig12-trois-variables.svg")

# 8a. TRACE ------------------------------------------------------------------------------------------------
f = Fig(820, 350, "TRACE : le tableau contient le passé et le futur")
xs = [0, 1, 1, 0, 5]; c_ = [0, 1, 1, 2, 3]
g = grid(f, 20, 14, [("x", "v", xs), ("c", "a", c_), ("t", "a", ["le même tableau dans tous les états"] * 5)], cw=108, rh=40, head=[f"état {i}" for i in range(5)], merge=("t",))
f.rect(g["X"](3) - 4, 4, 108, 154, "none", INK, 2)
f.text(20, 196, "Le tableau t", 15, "start", bold=True)
T = [0, 1, 0, 5, "?", "?"]
for i, v in enumerate(T):
    x0 = 94 + i * 108; f.rect(x0, 214, 100, 34, AUX if v != "?" else "#fff", KIND["a"][1], 1, None if v != "?" else "4 3")
    f.text(x0 + 50, 236, str(v), 14, mono=True); f.text(x0 + 50, 266, f"t[{i}]", 13, fill=SOFT, mono=True)
f.path("M 94 282 L 94 288 L 302 288 L 302 282", SOFT); f.text(198, 306, "passé, dans l'état 3 (c = 2)", 13)
f.line(360, 296, 360, 278, INK, 2, arrow=True); f.text(360, 312, "présent", 13, bold=True)
f.path("M 418 282 L 418 288 L 742 288 L 742 282", SOFT); f.text(580, 306, "futur", 13)
f.legend(94, 338, "va")
f.save("fig14-trace.svg")

# 8b. INSERT ------------------------------------------------------------------------------------------------
f = Fig(860, 320, "INSERT : k copies après chaque état, comptées par s")
f.text(20, 24, "Avant : chaque état porte le nombre k de copies demandées", 15, "start", bold=True)
v = ["a", "b", "c"]; k = [1, 3, 1]
grid(f, 20, 34, [("v", "v", v), ("k", "v", k)], cw=84, cols=[0.5, 3.5, 6.5])
st = [(i, r) for i in range(3) for r in range(k[i], -1, -1)]
for (i, r), (j, q) in zip(st, st[1:]): assert (r == 0 and j == i + 1 and q == k[j]) or (r and j == i and q == r - 1)
f.text(20, 132, "Après : s compte les copies qui restent", 15, "start", bold=True)
g = grid(f, 20, 146, [("v", "v", [v[i] for i, _ in st]), ("k", "v", [k[i] for i, _ in st]), ("s", "a", [r for _, r in st])], cw=84,
         inserted=[m for m in range(1, len(st)) if st[m][0] == st[m - 1][0]])
f.text(94, 268, "Quand s = 0, un pas du comportement de départ a lieu, et s repart de la nouvelle valeur de k.", 13, "start", SOFT)
f.legend(94, 300, "va", [("5 3", "état répété")])
f.save("fig15-insert.svg")

# 8c. dependances --------------------------------------------------------------------------------------------
f = Fig(900, 380, "Les théorèmes de la bibliothèque et ce dont ils dépendent")
def node(x, y, t, kind, w=150):
    fill, s = {"p": ("#ece4fb", "#7c3aed"), "t": ("#ffffff", "#57606a")}[kind]
    f.rect(x - w / 2, y - 17, w, 34, fill, s, 1.6, rx=6); f.text(x, y + 5, t, 14, mono=True)
P = {"TRACE": (170, 60), "INSERT": (640, 60), "History": (110, 150), "ProphecyArray": (290, 150), "InsertSteps": (490, 150), "Clock": (780, 150),
     "Prophecy": (290, 240), "Stuttering": (490, 240), "StutterSet": (300, 320)}
E_ = [("TRACE", "History"), ("TRACE", "ProphecyArray"), ("TRACE", "InsertSteps"), ("INSERT", "InsertSteps"), ("INSERT", "Clock"), ("History", "InsertSteps"),
      ("ProphecyArray", "Prophecy"), ("InsertSteps", "Stuttering"), ("Stuttering", "StutterSet"), ("History", "StutterSet")]
for a, b in E_:
    (x1, y1), (x2, y2) = P[a], P[b]
    if (a, b) == ("History", "InsertSteps"): f.path(f"M {x1+76} {y1+14} C 230 205, 380 205, {x2-60} {y2+20}", SOFT, 1.5, None, True)
    elif (a, b) == ("History", "StutterSet"): f.path(f"M {x1} {y1+17} L {x1} {y2} L {x2-79} {y2}", SOFT, 1.5, None, True)
    else: f.line(x1 + (x2 - x1) * 17 / (y2 - y1), y1 + 17, x2 - (x2 - x1) * 19 / (y2 - y1), y2 - 19, SOFT, 1.5, arrow=True)
LAB = {"InsertSteps": "AuxInsert"}
for k_, (x, y) in P.items(): node(x, y, k_ if k_ in ("TRACE", "INSERT") else LAB.get(k_, "Aux" + k_), "p" if k_ in ("TRACE", "INSERT") else "t")
f.text(20, 24, "Les deux formules admises", 13, "start", "#7c3aed", bold=True)
f.text(20, 366, "Les deux formules sont les théorèmes du module AuxKernel.", 13, "start", SOFT)
f.text(560, 330, "Chaque flèche : « sert à prouver ».", 13, "start", SOFT); f.text(560, 350, "Toutes les preuves utilisent aussi les quatre", 13, "start", SOFT)
f.text(560, 368, "règles d'introduction et d'élimination.", 13, "start", SOFT)
f.save("fig16-bibliotheque.svg")

# 9a. introduction ---------------------------------------------------------------------------------------------
f = Fig(850, 280, "Le témoin de l'introduction donne la ligne cachée, colonne par colonne")
xs = XS[:4]; ls = lasts(xs)
f.text(20, 24, "σ : la formule Seuil(last + 1)!Spec est vraie", 15, "start", bold=True)
g = grid(f, 20, 36, [("x", "v", xs), ("last", "i", ls)], cw=110)
g2 = grid(f, 20, 148, [("x", "v", xs), ("last", "i", ls), ("seuil", "h", [l + 1 for l in ls])], cw=110)
f.text(20, 136, "τ : on écrit la valeur de last + 1 dans la ligne seuil ; Seuil(seuil)!Spec est vraie", 15, "start", bold=True)
f.text(560, 220, "valeur calculée dans chaque", 13, "start", SOFT); f.text(560, 238, "état, à partir de cet état seul", 13, "start", SOFT)
f.legend(94, 266, "vih")
f.save("fig5-introduction.svg")

# 8d. du compteur d'INSERT au compteur voulu --------------------------------------------------------------------
f = Fig(900, 330, "Le compteur q s'obtient à partir du compteur s d'INSERT")
xs = [0, 1, 1, 0]; want = [1, 0, None, 1]            # copies voulues apres un changement de x ; l'etat 2 repete x sans changement
f.text(20, 24, "Avant : le troisième état répète la valeur de x", 15, "start", bold=True)
grid(f, 20, 34, [("x", "v", xs)], cw=88, cols=[1, 3.5, 5.5, 7.5])
N = [1, 0, 0, 1]; ks = [n + 1 for n in N]            # INSERT recoit N + 1
st = [(i, r) for i in range(4) for r in range(ks[i], -1, -1)]
X_ = [xs[i] for i, _ in st]; S_ = [r for _, r in st]
Q = []
for m, (i, r) in enumerate(st):
    if m == 0 or X_[m] != X_[m - 1]: Q.append(r - 1)
    elif r > S_[m - 1]: Q.append(0)
    else: Q.append(max(Q[-1] - 1, 0))
for m in range(1, len(st)):
    assert (X_[m] == X_[m - 1]) or Q[m - 1] == 0
    assert (Q[m] == max(Q[m - 1] - 1, 0)) or X_[m] != X_[m - 1]
f.text(20, 116, "Après : INSERT insère N + 1 copies de chaque état ; q n'en compte que N", 15, "start", bold=True)
g = grid(f, 20, 130, [("x", "v", X_), ("s", "a", S_), ("q", "a", Q)], cw=76, rh=36,
         inserted=[m for m in range(1, len(st)) if st[m][0] == st[m - 1][0]])
f.text(94, 262, "s repart après chaque état de départ, même si x n'a pas changé. q repart seulement quand x change.", 13, "start", SOFT)
f.text(94, 282, "Quand q ne change pas et que x ne change pas, le pas est un bégaiement de <<q, x>>.", 13, "start", SOFT)
f.legend(94, 314, "va", [("5 3", "état répété")])
f.save("fig17-compteur.svg")
