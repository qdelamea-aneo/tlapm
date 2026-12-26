#!/usr/bin/env python3
"""trace.py THEORY [SECONDS]: check one theory step by step, in a temporary copy.

THEORY is the path of a theory without .thy, for example Behaviors or checker/Checker.
A proof method that loops gives no error message in a batch build; this script prints
the last step that was started before the time limit. `isabelle` is searched in
$ISABELLE_HOME/bin and in the PATH."""
import glob, os, re, shutil, subprocess, sys, tempfile

# directory of the theory: the session that contains what it imports
PARENT = {"": 'HOL +\n sessions "HOL-Library"', "checker": "TLA_EE +", "proofs": "TLA_EE_Checker +"}

if len(sys.argv) < 2:
    sys.exit(__doc__)
top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
subdir, name = os.path.split(sys.argv[1])
seconds = sys.argv[2] if len(sys.argv) > 2 else "60"
source = os.path.join(top, subdir)
copy = tempfile.mkdtemp(prefix="isa-trace-")
log = os.path.join(copy, "trace.log")
open(log, "w").close()

lines = open(os.path.join(source, name + ".thy")).read().split("\n")
out, in_body, quotes, text = [], False, 0, 0
for number, line in enumerate(lines, 1):
    marked = line
    if in_body and quotes % 2 == 0 and text == 0:
        mark = f'File.append (Path.explode "{log}") "{number}\\n"'
        if re.match(r"(lemma|theorem|corollary|definition|fun|proposition)\b", line):
            marked = f"ML \\<open>{mark}\\<close> {line}"
        elif re.match(r"\s+(have|show|moreover|also|ultimately|finally|obtain|case|next|define|then|with|from)\b", line):
            marked = f"ML_prf \\<open>{mark}\\<close> {line}"
    in_body = in_body or line.strip() == "begin"
    quotes += line.count('"')
    text += line.count("\\<open>") - line.count("\\<close>")
    out.append(marked)

for theory in glob.glob(os.path.join(source, "*.thy")):
    shutil.copy(theory, copy)
with open(os.path.join(copy, name + ".thy"), "w") as f:
    f.write("\n".join(out) + "\n")
with open(os.path.join(copy, "ROOT"), "w") as f:
    f.write(f"session TRACE = {PARENT[subdir]}\n theories {name}\n")

env = dict(os.environ)
if "ISABELLE_HOME" in env:
    env["PATH"] = os.path.join(env["ISABELLE_HOME"], "bin") + os.pathsep + env["PATH"]
run = subprocess.run(
    ["isabelle", "build", "-o", "threads=2", "-o", "parallel_proofs=0", "-d", top, "-D", copy,
     "-o", "timeout=" + seconds], capture_output=True, text=True, env=env)
print(run.stdout[:7000])
started = open(log).read().split()
if started:
    print("last line started:", started[-1], lines[int(started[-1]) - 1])
shutil.rmtree(copy)
