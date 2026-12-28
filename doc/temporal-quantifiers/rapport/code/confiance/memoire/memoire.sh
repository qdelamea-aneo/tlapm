#!/bin/bash
# memoire.sh MODULE NOM=TLAPM... : memoire maximale et temps de calcul de tlapm seul, sans lancer les prouveurs (--noproving)
# MODULE est relatif a specifications/ de tlaplus/Examples (variable EXEMPLES) ; COMMUNITY contient les CommunityModules.
ici=$(cd "$(dirname "$0")" && pwd); m=$1; shift; f=$EXEMPLES/specifications/$m.tla; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
for v in "$@"; do
  w=$(mktemp -d); cd "$w"
  python3 -I - "$v" "$m" timeout -k 20 "${DELAI:-900}" "${v#*=}" --noproving --cleanfp -I "$COMMUNITY" -I "$(dirname "$f")" --cache-dir "$w/c" "$f" <<'P' | tee -a "$ici/resultats.txt"
import os, resource, subprocess, sys
v, m, c = sys.argv[1], sys.argv[2], sys.argv[3:]
n = subprocess.call(c, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
r = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"{v.split('=')[0]:<9} {m:<28} code {n}  {r.ru_maxrss // 1024:5d} Mo  {r.ru_utime + r.ru_stime:6.1f} s de calcul  charge {os.getloadavg()[0]:.1f}")
P
  rm -rf "$w"
done
