# Example 1 (MaxLow, MaxHigh), Num = {1, 2, 3}
from itertools import combinations
from refmap import search, table
NUM = (1, 2, 3)
HID = [(frozenset(c), b) for r in range(4) for c in combinations((0,)+NUM, r+1) for b in (False, True)]
def step(st):                          # states: (x, turn, m, h, s); h, s = None when absent
    x, turn, m, h, s = st
    if s not in (None, 0): return [(x, turn, m, h, s-1)]
    if turn == "client": return [(n, "server", m, h, None if s is None else 1) for n in NUM]
    k = max(x, m)
    return [(k, "client", k, None if h is None else h | {x}, s)]
def high(st, hid, st2, hid2):
    x, turn = st[:2]; y, turn2 = st2[:2]; (seen, stored), (seen2, stored2) = hid, hid2
    if (x, turn, hid) == (y, turn2, hid2): return True
    if turn == "client": return turn2 == "server" and y in NUM and hid == hid2
    if not stored: return turn2 == turn and x == y and stored2 and seen2 == seen | {x}
    return turn2 == "client" and y == max(seen) and not stored2 and seen2 == seen
table(["history", "stuttering"], lambda hist, stut: search(
    [(0, "client", 0, frozenset({0}) if hist else None, 0 if stut else None)],
    step, HID, lambda st, u: u == (frozenset({0}), False), high))
