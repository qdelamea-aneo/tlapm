# Example 3, second half (SnapLate, SnapSpec): one writer, RegVals = {0, 1}, a read sees at most MAXLEN
# values of the memory (longer ones are cut off).  usage: nomap_snap.py [number of readers]
import sys
from itertools import product, combinations
from refmap import search, table
R = range(int(sys.argv[1]) if len(sys.argv) > 1 else 2); V = (0, 1); MAXLEN = 3; B = "B"; I = "I"
HID = [(m, o, t) for m in V for o in product(V + (B,), repeat=len(R)) for t in V + (I,)]
put = lambda t, i, x: t[:i] + (x,) + t[i+1:]
def low(v):                            # (rd, wr, mem, seen, todo)
    rd, wr, mem, seen, todo = v
    for i in R:
        if rd[i] != B: yield (put(rd, i, B), wr, mem, put(seen, i, (mem,)), todo)
        else:
            for x in set(seen[i]): yield (put(rd, i, x), wr, mem, put(seen, i, ()), todo)
    if wr == I:
        for x in V: yield (rd, x, mem, seen, x)
    elif todo != I:
        s = tuple(z + (wr,) if z else z for z in seen)
        if all(len(z) <= MAXLEN for z in s): yield (rd, wr, wr, s, I)
    else: yield (rd, I, mem, seen, todo)
known = lambda v, p, i: v[3][i] and p[i] <= len(v[3][i])
def step(state):
    v, p, q = state
    if q: return [(v, p, q - {i}) for i in q]
    out = []
    for w in low(v):
        ps = [p]
        if p is not None:
            for i in R:
                if v[3][i] and not w[3][i]:
                    ps = [put(p, i, k) for k in range(1, MAXLEN + 1)] \
                         if p[i] <= len(v[3][i]) and w[0][i] == v[3][i][p[i]-1] else []
        for p2 in ps:
            if q is None: out.append((w, p2, None))
            elif p is None:            # no prediction: every read in progress may take a step
                out.append((w, p2, frozenset(i for i in R if w[3][i] and w[3][i] != v[3][i])))
            else: out.append((w, p2, frozenset(i for i in R if known(w, p2, i) and not known(v, p, i))))
    return out
def high(a, hid, b, hid2):
    (rd, wr), (rd2, wr2), (m, o, t), (m2, o2, t2) = a[0][:2], b[0][:2], hid, hid2
    if (rd, wr, hid) == (rd2, wr2, hid2): return True
    if wr == I and wr2 != I: return rd == rd2 and m == m2 and o == o2 and t2 == wr2
    if wr != I and wr2 == I: return rd == rd2 and hid == hid2 and t == I
    if wr != wr2: return False
    if rd == rd2 and o == o2: return wr != I and t == wr and m2 == wr and t2 == I
    if m != m2 or t != t2: return False
    if rd == rd2: return any(rd[i] == B and o[i] == B and o2 == put(o, i, m) for i in R)
    return any((rd[i] != B and rd2 == put(rd, i, B) and o2 == put(o, i, B)) or
               (rd[i] == B and o[i] != B and o2 == o and rd2 == put(rd, i, o[i])) for i in R)
rd0 = tuple(0 for _ in R)
table(["prophecy", "stuttering"], lambda proph, stut: search(
    [((rd0, I, 0, tuple(() for _ in R), I), p, frozenset() if stut else None)
     for p in (product(range(1, MAXLEN + 1), repeat=len(R)) if proph else [None])],
    step, HID, lambda st, u: u == (0, rd0, I), high))
