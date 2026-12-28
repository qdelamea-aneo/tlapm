# Les modules Lock, LockHS et LockHSBad de l'exemple publie (section 7.6), transcrits a la main, pour verifier la figure.
# Etat de Lock : ((pc[1], pc[2]), lock).  Etat de LockHS : (etat de Lock, h_turn, s), ou s est None (top) ou (ctxt, val).
P = (1, 2)
def lock(st):                                                      # les pas : (action, processus, etat suivant)
    pc, l = st
    for i in P:
        def a(x, l2): q = list(pc); q[i - 1] = x; return tuple(q), l2
        if pc[i - 1] == "l0": yield "l0", i, a("l1", l)
        if pc[i - 1] == "l1" and l == 1: yield "l1", i, a("cs", 0)
        if pc[i - 1] == "cs": yield "cs", i, a("l2", l)
        if pc[i - 1] == "l2": yield "l2", i, a("l0", 1)
def lockhs(bad):
    def pas(st):
        b, h, s = st
        if s is None:
            for x, i, n in lock(b):
                if not (bad and x == "l2" and h != 2): yield x, i, (n, h, (i, 2) if x == "l1" else None)
        else:
            i, v = s
            yield "inséré", i, (b, 3 - i, (i, 1)) if v == 2 else (b, h, None)
    return pas
def atteints(init, pas):
    vus, reste = {init}, [init]
    while reste:
        for _, _, n in pas(reste.pop()):
            if n not in vus: vus.add(n); reste.append(n)
    return vus
L0 = (("l0", "l0"), 1); H0 = (L0, 1, None)
# les nombres d'etats que donne TLC (code/exemples_publies/tlc.txt)
assert len(atteints(L0, lock)) == 12 and len(atteints(H0, lockhs(False))) == 28 == len(atteints(H0, lockhs(True)))
assert any(x == "l2" and i == 2 for st in atteints(H0, lockhs(False)) for x, i, _ in lockhs(False)(st))
assert not any(x == "l2" and i == 2 for st in atteints(H0, lockhs(True)) for x, i, _ in lockhs(True)(st))
def suivre(init, pas, actions):                                    # le processus 2 agit seul
    r = [init]
    for x in actions: r.append(next(n for y, i, n in pas(r[-1]) if y == x and i == 2))
    return r
