# Les comportements des figures : calcules, puis verifies pas a pas contre les specifications.
fs = frozenset
def fmt(s): return "{" + ",".join(map(str, sorted(s))) + "}"
def low_ok(b):                                                     # b : [(x, last)]
    assert b[0] == (0, 0)
    for (x, l), (y, m) in zip(b, b[1:]):
        assert (x, l) == (y, m) or (x == 0 and y > l and m == y) or (x != 0 and y == 0 and m == l), (x, l, y, m)
def high_ok(b):                                                    # b : [(x, shown, secret)]
    assert b[0] == (0, fs(), 0)
    for (x, sh, se), (y, sh2, se2) in zip(b, b[1:]):
        choose = x == 0 == y and se == 0 != se2 and sh == sh2
        show = x == 0 and se != 0 and se not in sh and y == se and sh2 == sh | {se} and se2 == 0
        clear = x != 0 and y == 0 and (sh, se) == (sh2, se2)
        assert (x, sh, se) == (y, sh2, se2) or choose or show or clear, (x, sh, se, y, sh2, se2)
def lasts(xs):
    r, l = [], 0
    for x in xs: l = x or l; r.append(l)
    return r
def history(xs):
    h = [fs()]
    for u, w in zip(xs, xs[1:]): h.append(h[-1] | {w} if u != w and w != 0 else h[-1])
    return h
def prophecy(xs, default):                                         # le prochain nombre affiche
    return [next((w for u, w in zip(xs[i:], xs[i + 1:]) if u != w and w != 0), default) for i in range(len(xs))]
def insert(xs):                                                    # AuxStuttering : 1 pas quand x devient 0
    out = []
    for i, x in enumerate(xs):
        if x == 0: out += [(i, 1), (i, 0)]
        else: out.append((i, 0))
    return out
