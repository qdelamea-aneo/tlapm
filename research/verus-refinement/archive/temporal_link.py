#!/usr/bin/env python3
r"""
Direct temporal refinement check in SMT (experiment T3).

    temporal_link.py <verus_temporal.smt2> <tlaps_O1.smt> <tlaps_O2.smt> <out.smt2>
                     [--z3 PATH] [--mbqi] [--no-hint]

Hypothesis side (Verus): the *Verus-generated* SMT encoding of the temporal
formula   c_spec() == lift_state(init) /\ always(lift_action(next))
from the verus-tla embedding (behaviours are spec_fn(nat) -> CState).

Goal side (TLA+): TLAPS has no SMT encoding of [] (its SMT front-end turns
[][A]_v into an opaque higher-order atom), so we give the TLA+ formula its
standard trace semantics over N, built from the TLAPS SMT encodings of the
action-level formulas, lambda-abstracted over the state variable:

    tla%Init(u)       := consequent of O1   (A!Init  with x <- VX(u))
    tla%BoxNext(u,v)  := consequent of O2   ([A!Next]_VX(s) with s,s' <- u,v)
    Spec_T(tau)       := tla%Init(tau 0) /\ \A i >= 0 : tla%BoxNext(tau i, tau (i+1))

with tau(i) = emb(sigma(i)) and sigma(i) = ex.nat_to_state(i) (Verus side).
The negated goal is skolemized by hand (constant i0).  Optionally, a
semantically empty "hint" term asks the e-matcher to instantiate Verus's
`always` at the skolem point, exactly what `assert forall .. by { .. }`
does in the Verus proof.
"""
import re
import subprocess
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
import link  # noqa: E402


def parse_sexp(text, i=0):
    """Return (sexp, next_index). Atoms are strings, lists are lists."""
    while text[i].isspace():
        i += 1
    if text[i] == "(":
        lst, i = [], i + 1
        while True:
            while text[i].isspace():
                i += 1
            if text[i] == ")":
                return lst, i + 1
            e, i = parse_sexp(text, i)
            lst.append(e)
    if text[i] == "|":
        j = text.index("|", i + 1)
        return text[i:j + 1], j + 1
    m = re.compile(r"[^\s()]+").match(text, i)
    return m.group(0), m.end()


def show(e):
    return e if isinstance(e, str) else "(" + " ".join(show(x) for x in e) + ")"


def subst(e, m):
    if isinstance(e, str):
        return m.get(e, e)
    return [subst(x, m) for x in e]


def consequent(goal_text):
    """Goal is (assert (! (not (=> HYP CONS)) :named |Goal|)); return CONS."""
    body = goal_text[goal_text.index("(assert"):]
    e, _ = parse_sexp(body)
    named = e[1]            # (! (not ...) :named |Goal|)
    neg = named[1]          # (not (=> H C))
    assert neg[0] == "not" and neg[1][0] == "=>", show(neg)
    return neg[1][2]


V = "counter!t%"
CS = V + "plain.t%CState."
EX = V + "tla_defs.t%Execution."


def sigma(i):
    return (f"(%%apply%%0 ({EX}/Execution/nat_to_state ex!) (I {i}))")


def main():
    args = sys.argv[1:]
    z3, mbqi, hint = "z3", False, True
    if "--z3" in args:
        k = args.index("--z3"); z3 = args[k + 1]; del args[k:k + 2]
    if "--mbqi" in args:
        args.remove("--mbqi"); mbqi = True
    global V, CS, EX
    if "--crate" in args:
        k = args.index("--crate"); c = args[k + 1]; del args[k:k + 2]
        V = c + "!t%"; CS = V + "plain.t%CState."; EX = V + "tla_defs.t%Execution."
        link.BINDINGS["plain"] = __import__("json").loads(
            __import__("json").dumps(link.BINDINGS["plain"]).replace("counter!", c + "!"))
    if "--no-hint" in args:
        args.remove("--no-hint"); hint = False
    vpath, o1, o2, out = args

    vctx = link.verus_context(vpath)
    vctx = vctx.replace("(set-option :smt.mbqi false)\n",
                        f"(set-option :smt.mbqi {'true' if mbqi else 'false'})\n"
                        "(set-option :smt.solve_eqs false)\n", 1)
    c1, g1 = link.tlaps_parts(o1)
    c2, g2 = link.tlaps_parts(o2)
    # O2's context declares everything O1 needs (+ IntPlus); check it.
    for sym in set(re.findall(r"smt__\w+", show(consequent(g1)))):
        assert sym in c2 or sym.startswith("smt__VARIABLE"), sym
    for m in re.finditer(r"\(declare-fun (\S+) \(([^)]*)\)", c2):
        link._DECLS[m.group(1)] = m.group(2)

    s, sp = "smt__VARIABLE__s__", "smt__VARIABLE__s____prime"
    init_c = show(subst(consequent(g1), {s: "u"}))
    next_c = show(subst(consequent(g2), {s: "u", sp: "v"}))

    b = link.BINDINGS["plain"]
    hint_term = (
        f"(declare-fun link%hint (Bool) Bool)\n"
        f"(assert (link%hint ({V}tla_defs.impl&%1.satisfied_by.? $ TYPE%{CS} "
        f"(Poly%{V}tla_defs.t%TempPred. ({V}tla_defs.lift_action.? $ TYPE%{CS} "
        f"(Poly%t%fun%2. ({V}temporal.c_next_pred.? (I 0))))) "
        f"(Poly%{EX} ({V}tla_defs.impl&%0.suffix.? $ TYPE%{CS} (Poly%{EX} ex!) (I i0))))))\n")

    text = (vctx
            + "\n;; ===================== TLAPS context (O2) =====================\n"
            + c2 + link.bridge(b)
            + ";; ===================== TLA+ actions, lambda-abstracted from TLAPS goals\n"
            + f"(define-fun tla%Init ((u Idv)) Bool {init_c})\n"
            + f"(define-fun tla%BoxNext ((u Idv) (v Idv)) Bool {next_c})\n"
            + ";; ===================== Verus hypothesis: ex |= c_spec()\n"
            + f"(declare-const ex! {EX})\n"
            + f"(assert (has_type (Poly%{EX} ex!) (TYPE%{EX} $ TYPE%{CS})))\n"
            + f"(assert ({V}tla_defs.impl&%1.satisfied_by.? $ TYPE%{CS} "
              f"(Poly%{V}tla_defs.t%TempPred. ({V}temporal.c_spec.? (I 0))) (Poly%{EX} ex!)))\n"
            + ";; ===================== Negated goal: not (map(ex) |= Init /\\ [][Next]_x)\n"
            + ";; skolemized:  ~Init(tau 0)  \\/  (i0 >= 0 /\\ ~BoxNext(tau i0, tau (i0+1)))\n"
            + "(declare-const i0 Int)\n"
            + (hint_term if hint else "")
            + f"(assert (or (not (tla%Init (link%emb {sigma(0)})))\n"
              f"            (and (>= i0 0) (not (tla%BoxNext (link%emb {sigma('i0')}) "
              f"(link%emb {sigma('(+ i0 1)')}))))))\n"
            + "(set-option :rlimit 30000000)\n(check-sat)\n(get-info :reason-unknown)\n")
    open(out, "w").write(text)
    try:
        r = subprocess.run([z3, "-T:60", out], capture_output=True, text=True, timeout=90)
    except subprocess.TimeoutExpired:
        print(f"{out}: timeout"); return
    print(f"{out}: {r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.stderr.strip()}")
    if "error" in r.stdout or r.stderr.strip():
        print(r.stdout[:3000], r.stderr[:2000])


if __name__ == "__main__":
    main()
