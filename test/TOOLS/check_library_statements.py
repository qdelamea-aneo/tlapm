#!/usr/bin/env python3
"""Compare the statements of the Aux modules of the library with their proofs.

usage: check_library_statements.py [library directory]

Module X states THEOREM T without proof; module X_proofs proves THEOREM
T_proved.  This script checks that the two statements are the same text, that
every theorem has a proof, and that no proof of X_proofs uses a theorem of
its own module X, or an OMITTED or missing proof.  It also checks that the
modules do not depend on each other in a circle.
"""
import glob, os, re, sys

lib = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "..", "library")

def text(path):
    s = open(path).read()
    while True:                                     # comments may be nested
        t = re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", " ", s, flags=re.S)
        if t == s: break
        s = t
    return re.sub(r"\\\*.*", "", s)

def theorems(s):
    """name -> (statement, proof)"""
    out = {}
    for part in re.split(r"\n(?=THEOREM|LEMMA|----|====)", s):
        m = re.match(r"(?:THEOREM|LEMMA)\s+(\w+)\s*==\s*(.*)", part, re.S)
        if m:
            b = re.split(r"\n(?=\s*(?:BY|OBVIOUS|OMITTED|PROOF|<\d+>))|\s(?=OMITTED\b)", m.group(2), maxsplit=1)
            stmt = re.split(r"\n\n", b[0])[0] if len(b) == 1 else b[0]
            out[m.group(1)] = (" ".join(stmt.split()), b[1] if len(b) > 1 else None)
    return out

bad = []
count = 0
for path in sorted(glob.glob(os.path.join(lib, "Aux*.tla"))):
    if path.endswith("_proofs.tla"): continue
    name = os.path.basename(path)[:-4]
    stated = theorems(text(path))
    body = text(path[:-4] + "_proofs.tla")
    proved = theorems(body)
    for t, (stmt, proof) in stated.items():
        count += 1
        if proof is not None: bad.append(f"{name}: {t} has a proof in the module of the statements")
        if t + "_proved" not in proved: bad.append(f"{name}: {t} is not proved"); continue
        if proved[t + "_proved"][0] != stmt:
            bad.append(f"{name}: two different statements of {t}\n  {stmt}\n  {proved[t + '_proved'][0]}")
        if re.search(r"(?<!!)\b" + t + r"\b(?!_)", body): bad.append(f"{name}_proofs uses {t}, which is not proved")
    for t, (stmt, proof) in proved.items():
        if proof is None or re.search(r"\bOMITTED\b", proof): bad.append(f"{name}_proofs: no proof of {t}")
uses = {}                                       # X -> modules whose statements the proofs of X use
for path in glob.glob(os.path.join(lib, "Aux*_proofs.tla")):
    name = os.path.basename(path)[:-11]
    s = text(path)
    found = set(re.findall(r"INSTANCE\s+(Aux\w+)", s))
    for e in re.findall(r"EXTENDS\s+([\w\s,]+?)\n(?=\s*\n|\S)", s): found |= set(re.findall(r"Aux\w+", e))
    uses[name] = found - {name}
order = []
while len(order) < len(uses):
    ready = [n for n in sorted(uses) if n not in order and uses[n] <= set(order)]
    if not ready: bad.append(f"circular proofs among {sorted(set(uses) - set(order))}"); break
    order += ready
print("\n".join(bad) if bad else f"{count} statements, all proved as they are stated; order of the proofs: {' '.join(order)}")
sys.exit(1 if bad else 0)
