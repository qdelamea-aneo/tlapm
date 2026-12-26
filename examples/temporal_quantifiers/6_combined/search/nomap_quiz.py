# QuizLow, QuizHigh with the numbers 1..3.  A prediction that is never used may be any number, also 4.
from itertools import combinations, product
from refmap import search
T = range(1, 4); P = range(1, 5)
HID = [(frozenset(c), n) for r in range(4) for c in combinations(T, r) for n in range(0, 5)]
def step(st):                          # (x, last, h, p, s); None when absent
    x, last, h, p, s = st
    if s: return [(x, last, h, p, 0)]
    if x == 0:
        return [(y, y, None if h is None else h | {y}, q, None if s is None else 0)
                for y in T if y > last and (p is None or y == p) for q in ([None] if p is None else P)]
    return [(0, last, h, p, None if s is None else 1)]
def high(st, hid, st2, hid2):
    x, y, (shown, sec), (shown2, sec2) = st[0], st2[0], hid, hid2
    if (x, hid) == (y, hid2): return True
    if x == 0 and y == 0: return sec == 0 and sec2 != 0 and shown2 == shown                 # Choose
    if x == 0: return y == sec and sec not in shown and shown2 == shown | {sec} and sec2 == 0 # Show
    return y == 0 and hid2 == hid                                                             # Clear
for hist, proph, stut in product((False, True), repeat=3):
    n, r = search([(0, 0, frozenset() if hist else None, p, 1 if stut else None)
                   for p in (P if proph else [None])],
                  step, HID, lambda st, u: u == (frozenset(), 0), high)
    f = lambda b: "yes" if b else "no "
    print(f"history: {f(hist)}  prophecy: {f(proph)}  stuttering: {f(stut)}  {n:5} states"
          f"   refinement mapping: {'EXISTS' if r else 'none'}", flush=True)
