#!/usr/bin/env python3
"""Verifie que chaque bloc ```tla des fichiers donnes est recopie d'un module .tla (espaces et commentaires ignores).
usage, depuis le dossier du rapport :
    [DEPOT=<racine du depot de tlapm>] [EWD=<dossier ewd998 de tlaplus/Examples>] python3 code/verifie_extraits.py partie*.md annexe*.md defauts.md
Un bloc peut reunir plusieurs modules, ou sauter des lignes, marquees par "..." : chaque morceau est alors cherche a part.
code de retour 1 si un extrait n'est pas trouve"""
import os, re, sys, glob
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEPOT = os.environ.get("DEPOT", os.path.join(R, "../../..")); EWD = os.environ.get("EWD")
PUBLIE = "FoldFunctionOnSet"                      # extrait d'un module publie, EWD998, qui n'est pas dans le depot (section 18.5)
def norm(t):
    t = re.sub(r"\(\*.*?\*\)", " ", t, flags=re.S); t = re.sub(r"\\\*.*", " ", t)
    return " ".join(t.split())
def modules(t):                                   # le texte, coupe avant et apres chaque module de premier niveau
    L, cur, d = [], [], 0
    for l in t.split("\n"):
        if re.match(r"-{4,} *MODULE", l):
            if d == 0: L.append(cur); cur = []
            d += 1
        cur.append(l)
        if re.match(r"={4,}", l):
            d -= 1
            if d == 0: L.append(cur); cur = []
    return [norm("\n".join(x)) for x in L + [cur] if norm("\n".join(x))]
if len(sys.argv) < 2: sys.exit(__doc__)
dossiers = [R + "/code", DEPOT + "/library", DEPOT + "/examples/temporal_quantifiers", DEPOT + "/test/soundness_tests"] + ([EWD] if EWD else [])
src = [norm(open(f).read()) for d in dossiers for f in glob.glob(d + "/**/*.tla", recursive=True)]
la = lambda b: any(b in s for s in src)
n = bad = 0
for md in sys.argv[1:]:
    t = open(md).read()
    for m in re.finditer(r"```tla\n(.*?)```", t, re.S):
        for part in re.split(r"\n\s*\.\.\.\s*\n", m[1]):
            n += 1; ligne = t[:m.start()].count("\n") + 1
            if la(norm(part)) or all(map(la, modules(part))): continue
            if PUBLIE in part and not EWD: print("non controle (donner EWD) :", md, "ligne", ligne); continue
            bad += 1; print("INTROUVABLE", md, "ligne", ligne, "\n", part[:200])
print(n, "extraits, non trouves :", bad); sys.exit(bool(bad))
