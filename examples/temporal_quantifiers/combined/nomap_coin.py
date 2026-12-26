# Example 2b (CoinLow, CoinHigh), Side = {"heads", "tails"}
from refmap import search, table
SIDE = ("heads", "tails")
HID = SIDE + ("none",)
def step(st):                          # (x, p, s); None when absent
    x, p, s = st
    if s not in (None, 0): return [(x, p, s-1)]
    z = None if s is None else 0
    if x == "ready": return [("tossed", p, None if s is None else 1)]
    if x == "tossed": return [(y, q, z) for y in SIDE if p in (None, y)
                              for q in ([None] if p is None else SIDE)]
    return [("ready", p, z)]
def high(st, c, st2, d):
    x, y = st[0], st2[0]
    if (x, c) == (y, d): return True
    if x == "ready": return y == "tossed" and c == d
    if x == "tossed" and c == "none": return y == x and d in SIDE
    if x == "tossed": return y == c and d == "none"
    return y == "ready" and c == d
table(["prophecy", "stuttering"], lambda proph, stut: search(
    [("ready", p, 0 if stut else None) for p in (SIDE if proph else [None])],
    step, HID, lambda st, u: u == "none", high))
