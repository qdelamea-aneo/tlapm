# Example 2a (TicketLow, TicketHigh), tickets 0..3
from itertools import combinations
from refmap import search, table
T = range(4)
HID = [(frozenset(c), n) for r in range(5) for c in combinations(T, r) for n in range(-1, 5)]   # 4 is a ticket that is never printed
def step(st):                          # (x, last, h, p); None when absent
    x, last, h, p = st
    if x == -1:
        return [(y, y, None if h is None else h | {y}, q) for y in T if y > last
                and (p is None or y == p) for q in ([None] if p is None else T)]
    return [(-1, last, h, p)]
def high(st, hid, st2, hid2):
    x, y, (used, nxt), (used2, nxt2) = st[0], st2[0], hid, hid2
    if (x, hid) == (y, hid2): return True
    if x == -1 and y != -1: return y == nxt and used2 == used | {nxt} and nxt2 == -1
    return x != -1 and y == -1 and used2 == used and nxt2 in range(5) and nxt2 not in used
table(["history", "prophecy"], lambda hist, proph: search(
    [(-1, -1, frozenset() if hist else None, p) for p in (T if proph else [None])],
    step, HID, lambda st, u: u[0] == frozenset() and u[1] in range(5), high))
