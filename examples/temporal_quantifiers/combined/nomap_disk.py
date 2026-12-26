# Example 4 (DiskLow, DiskHigh), Val = {0, 1}, Unknown = "?"; steps only, fairness is not considered
from refmap import search, table
VAL = (0, 1)
HID = [(r, d) for r in VAL for d in (False, True)]
def low(v):                            # (st, arg, ans, d1, d2, ok, pc)
    st, arg, ans, d1, d2, ok, pc = v
    if st == "idle":
        for x in VAL: yield ("write", x, ans, d1, d2, ok, pc)
        yield ("read", arg, ans, d1, d2, ok, pc)
    if st == "write" and pc == 1: yield (st, arg, ans, arg if ok else d1, d2, ok, 2)
    if st == "write" and pc == 2: yield (st, arg, ans, d1, arg, ok, 3)
    if st == "write" and pc == 3: yield ("idle", arg, arg, d1, d2, ok, 1)
    if st == "read": yield ("idle", arg, d1 if ok else d2, d1, d2, ok, pc)
    if st == "down": yield ("idle", arg, ans, d1, d1 if ok else d2, ok, pc)
    if ok: yield (st, arg, ans, d1, d2, False, pc)
    if st != "down": yield ("down", arg, "?", d1, d2, ok, 1)
def split(v): return v[5] and v[3] != v[4]
def step(state):
    v, p, s = state
    if s: return [(v, p, s-1)]
    out = []
    for w in low(v):
        z = None if s is None else int(w[0] == "read" and v[0] != "read")
        if p is None: out.append((w, p, z))
        elif split(v) and not split(w):
            if w[5] == p: out += [(w, q, z) for q in (False, True)]
        else: out.append((w, p, z))
    return out
def high(a, hid, b, hid2):
    (st, arg, ans), (st2, arg2, ans2), (reg, did), (reg2, did2) = a[0][:3], b[0][:3], hid, hid2
    if (st, arg, ans, hid) == (st2, arg2, ans2, hid2): return True
    same = reg == reg2 and did == did2
    if st == "idle" and st2 == "write": return ans == ans2 and same
    if st == "idle" and st2 == "read": return (arg, ans) == (arg2, ans2) and same
    if st in ("read", "write") and (st2, arg2, ans2) == (st, arg, ans):
        return not did and did2 and reg2 == (arg if st == "write" else reg)
    if st in ("read", "write") and st2 == "idle":
        return did and ans2 == reg and not did2 and arg2 == arg and reg2 == reg
    if st != "down" and st2 == "down": return ans2 == "?" and not did2 and arg2 == arg and reg2 == reg
    return st == "down" and st2 == "idle" and (arg, ans) == (arg2, ans2) and same
table(["prophecy", "stuttering"], lambda proph, stut: search(
    [(("idle", 0, 0, 0, 0, True, 1), p, 0 if stut else None)
     for p in ((False, True) if proph else (None,))],
    step, HID, lambda st, u: u == (0, False), high))
