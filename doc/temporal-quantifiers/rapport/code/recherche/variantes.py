# Pour chacune des cinq specifications et chacun des 8 choix de variables auxiliaires, cherche (parmi
# TOUTES les fonctions) une correspondance des etats de QuizLow vers la variable cachee.
# Nombres affiches : 1..N ; une prediction jamais utilisee peut aussi valoir N+1.
import sys
from itertools import combinations, product
from refmap import search
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3
T = range(1, N + 1); P = range(1, N + 2)
def step(st):                          # (x, last, h, p, s) ; None si la variable est absente
    x, last, h, p, s = st
    if s: return [(x, last, h, p, 0)]
    if x == 0:
        return [(y, y, None if h is None else h | {y}, q, None if s is None else 0)
                for y in T if y > last and (p is None or y == p) for q in ([None] if p is None else P)]
    return [(0, last, h, p, None if s is None else 1)]
SETS = [frozenset(c) for r in range(N + 1) for c in combinations(T, r)]
def seuil(x, a, y, b):
    return (x == 0 and y >= a and y > 0 and b == y + 1) or (x != 0 and y == 0 and b == a)
def memoire(x, a, y, b):
    return (x == 0 and y != 0 and y not in a and b == a | {y}) or (x != 0 and y == 0 and b == a)
def annonce(x, a, y, b):
    return (x == 0 and y != 0 and y == a and b == 0) or (x != 0 and y == 0 and b != 0)
def pret(x, a, y, b):
    return (x == 0 and y == 0 and not a and b) or (x == 0 and y != 0 and a and not b) or \
           (x != 0 and y == 0 and not b)
def high(x, a, y, b):
    (sh, se), (sh2, se2) = a, b
    if x == 0 and y == 0: return se == 0 and se2 != 0 and sh2 == sh
    if x == 0: return y == se and se not in sh and sh2 == sh | {se} and se2 == 0
    return y == 0 and a == b
SPECS = [("QuizSeuil",   range(0, N + 3), lambda u: u == 1, seuil),
         ("QuizMemoire", SETS, lambda u: not u, memoire),
         ("QuizAnnonce", range(0, N + 2), lambda u: u != 0, annonce),
         ("QuizPret",    [False, True], lambda u: not u, pret),
         ("QuizHigh",    list(product(SETS, range(0, N + 2))), lambda u: u == (frozenset(), 0), high)]
print(f"nombres 1..{N}      " + "  ".join(f"{('h' if a else '-')+('p' if b else '-')+('s' if c else '-')}"
                                         for a, b, c in product((0, 1), repeat=3)))
for name, hid, init, act in SPECS:
    row = []
    for hist, proph, stut in product((False, True), repeat=3):
        inits = [(0, 0, frozenset() if hist else None, p, 1 if stut else None) for p in (P if proph else [None])]
        _, r = search(inits, step, list(hid), lambda st, u: init(u),
                      lambda st, u, st2, w: (st[0] == st2[0] and u == w) or act(st[0], u, st2[0], w))
        row.append("oui" if r else " . ")
    print(f"{name:12}     " + "  ".join(row), flush=True)
