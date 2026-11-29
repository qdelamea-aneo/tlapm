#!/usr/bin/env python3
r"""
SMT-level linker between a Verus module encoding and a TLAPS obligation.

    link.py <verus_module.smt2> <tlaps_obligation.smt> <binding> <out.smt2> [--z3 PATH]

The TLAPS obligation was produced from CounterRefinement.tla, where the Verus
machine is imported as *uninterpreted* TLA+ constant operators (VInit, VNext,
VX).  The Verus file supplies the real definitions (spec fns encoded by Verus
as SMT functions over the `Poly` universe).  The linker builds one SMT problem:

    [Verus context]  prelude + datatypes + function axioms (everything before
                     the first per-function `(push)`)
    [TLAPS context]  sort Idv, TLA+ axioms, declarations of VInit/VNext/VX, s, s'
    [Bridge]         a *definitional extension* that interprets the TLA+
                     constants by the Verus functions:
                       emb  : Poly -> Idv   (Verus value seen as a TLA+ value)
                       einv : Idv  -> Poly  with einv(emb p) = p  (emb injective)
                       VInit(u) = TRUE  <=> u = emb(einv u) /\ has_type(einv u, T) /\ init(einv u)
                       VNext(u,v)= TRUE <=> (same for u, v) /\ next(einv u, einv v)
                       VX(u)            =   Cast_Int(field_x(einv u))   (refinement mapping)
    [Goal]           the negated TLAPS goal, untouched.

Because VInit/VNext/VX are universally quantified parameters of the TLAPS
obligation (NEW CONSTANT), interpreting them by a consistent definition is a
sound instantiation: `unsat` means the obligation holds for the Verus machine.
"""
import re
import subprocess
import sys

# ---------------------------------------------------------------------------
# Bindings: TLA+ constant  ->  Verus symbol(s)
# ---------------------------------------------------------------------------
BINDINGS = {
    # Plain spec functions (module `plain` of counter.rs)
    "plain": {
        "type": "TYPE%counter!t%plain.t%CState.",
        "reveal": [],
        "preds": {
            "smt__CONSTANT__VInit__": "counter!t%plain.init.?",
            "smt__CONSTANT__VNext__": "counter!t%plain.next.?",
        },
        # VX(u) = Cast_Int( <expr over p> )
        "maps": {
            "smt__CONSTANT__VX__":
                "(counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. {p}))",
        },
    },
    # VerusSync state machine (module `sm` of counter.rs). init/next are
    # #[verifier::opaque]: their fuel is not in fuel_defaults, so the linker
    # must "reveal" them (assert their fuel), as `reveal(..)` does in Verus.
    "sm": {
        "type": "TYPE%counter!t%sm.t%CounterSM.t%State.",
        "reveal": [],   # filled from the command line with --reveal
        "preds": {
            "smt__CONSTANT__VInit__": "counter!t%sm.t%CounterSM.impl&%4.init.?",
            "smt__CONSTANT__VNext__": "counter!t%sm.t%CounterSM.impl&%4.next.?",
        },
        "maps": {
            "smt__CONSTANT__VX__":
                "(counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State. {p}))",
        },
    },
}


def verus_context(path):
    """Everything up to (excluding) the first top-level `(push)`."""
    out = []
    for line in open(path):
        if line.startswith("(push)"):
            break
        out.append(line)
    return "".join(out)


def tlaps_parts(path):
    """Split a TLAPS .smt file into (context, goal). Drops set-logic/check-sat/exit."""
    text = open(path).read()
    text = re.sub(r"^\(set-logic[^\n]*\n", "", text, flags=re.M)
    text = re.sub(r"^\((check-sat|exit)\)\s*$", "", text, flags=re.M)
    i = text.index(";; Goal")
    return text[:i], text[i:]


def bridge(b):
    T = b["type"]
    tt = "smt__TLA____Tt__Idv"
    lines = [
        ";; ===================== Bridge (definitional extension) =====================",
        "(declare-fun link%emb (Poly) Idv)",
        "(declare-fun link%einv (Idv) Poly)",
        "(assert (! (forall ((p Poly)) (! (= (link%einv (link%emb p)) p)"
        " :pattern ((link%emb p)))) :named link%emb_injective))",
        "(define-fun link%is_state ((u Idv)) Bool"
        f" (and (= u (link%emb (link%einv u))) (has_type (link%einv u) {T})))",
    ]
    for tla, verus in b["preds"].items():
        arity = len(re.findall(r"Idv", decl_of(tla)))
        us = [f"u{k}" for k in range(arity)]
        binders = " ".join(f"({u} Idv)" for u in us)
        guard = " ".join(f"(link%is_state {u})" for u in us)
        call = f"({verus} {' '.join(f'(link%einv {u})' for u in us)})"
        lines.append(
            f"(assert (! (forall ({binders}) (! (= (= ({tla} {' '.join(us)}) {tt})"
            f" (and {guard} {call})) :pattern (({tla} {' '.join(us)}))))"
            f" :named link%def_{tla}))")
    for tla, expr in b["maps"].items():
        lines.append(
            f"(assert (! (forall ((u Idv)) (! (= ({tla} u)"
            f" (smt__TLA____Cast__Int {expr.format(p='(link%einv u)')}))"
            f" :pattern (({tla} u)))) :named link%def_{tla}))")
    lines.append("(assert fuel_defaults)")
    for f in b["reveal"]:
        lines.append(f"(assert (fuel_bool {f}))")
    return "\n".join(lines) + "\n"


_DECLS = {}


def decl_of(sym):
    return _DECLS[sym]


def main():
    args = sys.argv[1:]
    z3 = "z3"
    reveal = []
    extra = []
    while "--z3" in args:
        k = args.index("--z3"); z3 = args[k + 1]; del args[k:k + 2]
    while "--reveal" in args:
        k = args.index("--reveal"); reveal.append(args[k + 1]); del args[k:k + 2]
    crate = "counter"
    while "--crate" in args:
        k = args.index("--crate"); crate = args[k + 1]; del args[k:k + 2]
    while "--extra" in args:
        k = args.index("--extra"); extra.append(open(args[k + 1]).read()); del args[k:k + 2]
    vpath, tpath, bname, out = args
    import json
    b = json.loads(json.dumps(BINDINGS[bname]).replace("counter!", crate + "!"))
    b["reveal"] = b["reveal"] + reveal
    vctx = verus_context(vpath)
    tctx, goal = tlaps_parts(tpath)
    for m in re.finditer(r"\(declare-fun (\S+) \(([^)]*)\)", tctx):
        _DECLS[m.group(1)] = m.group(2)
    # Verus runs z3 with auto_config=false; in that mode z3's `solve_eqs`
    # preprocessing eliminates TLAPS-style unit equalities `(= (Op s) Tt)` and
    # the bridge quantifiers are never instantiated (z3 answers `unknown`).
    vctx = vctx.replace("(set-option :smt.mbqi false)\n",
                        "(set-option :smt.mbqi false)\n(set-option :smt.solve_eqs false)\n", 1)
    text = (vctx
            + "\n;; ===================== TLAPS context =====================\n"
            + tctx + bridge(b) + "".join(extra) + goal
            + "\n(set-option :rlimit 30000000)\n(check-sat)\n(get-info :reason-unknown)\n")
    open(out, "w").write(text)
    r = subprocess.run([z3, out], capture_output=True, text=True, timeout=120)
    print(f"{out}: {r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.stderr.strip()}")
    if r.stderr.strip() or "error" in r.stdout:
        print(r.stdout[:2000], r.stderr[:2000])


if __name__ == "__main__":
    main()
