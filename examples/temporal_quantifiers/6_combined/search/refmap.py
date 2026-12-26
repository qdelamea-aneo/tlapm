# Exhaustive search for a refinement mapping between two finite specifications.
#   inits, step(state) -> successors        the implementation, auxiliary variables included
#   hidden                                  the candidate values of the hidden variables
#   high_init(state, hid), high_step(state, hid, state2, hid2)   the abstract specification
# A refinement mapping is a function f from reachable states to `hidden` such that initial states are
# mapped to initial states and every step to an abstract step or to a stuttering step (high_step has
# to accept both).  The search is complete: arc consistency, then backtracking.
def search(inits, step, hidden, high_init, high_step):
    states, todo, edges = set(inits), list(inits), []
    while todo:
        a = todo.pop()
        for b in step(a):
            if a != b: edges.append((a, b))
            if b not in states: states.add(b); todo.append(b)
    dom = {a: set(hidden) for a in states}
    for a in inits: dom[a] = {u for u in hidden if high_init(a, u)}
    adj = {a: [] for a in states}
    for e in edges: adj[e[0]].append(e); adj[e[1]].append(e)
    def prune(dom, work):
        work = set(work)
        while work:
            a, b = work.pop()
            da = {u for u in dom[a] if any(high_step(a, u, b, w) for w in dom[b])}
            db = {w for w in dom[b] if any(high_step(a, u, b, w) for u in da)}
            if not da or not db: return None
            if da != dom[a]: dom[a] = da; work.update(adj[a])
            if db != dom[b]: dom[b] = db; work.update(adj[b])
        return dom
    dom = prune(dom, edges)
    stack = [dom] if dom else []
    while stack:
        dom = stack.pop()
        many = [a for a in states if len(dom[a]) > 1]
        if not many: return len(states), dom
        a = min(many, key=lambda k: len(dom[k]))
        for u in dom[a]:
            d = prune({**dom, a: {u}}, adj[a])
            if d: stack.append(d)
    return len(states), None

def table(names, run):
    from itertools import product
    for flags in product((False, True), repeat=len(names)):
        n, r = run(*flags)
        print("  ".join(f"{k}: {'yes' if f else 'no ':3}" for k, f in zip(names, flags)),
              f" {n:5} states   refinement mapping: {'EXISTS' if r else 'none'}", flush=True)
