#!/bin/bash
# Les exemples de defauts.md dont le texte est donne en entier : chaque theoreme final est faux.
# usage : AMONT=/chemin/tlapm PREMIERE=/chemin/tlapm DECRITE=/chemin/tlapm ./lancer.sh > resultats.txt
#   une variable absente fait sauter la version.
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
ici=$(cd "$(dirname "$0")" && pwd); w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
for f in N09/Essai N12/Essai G05/Essai G07/Main V02/Main; do for v in AMONT PREMIERE DECRITE; do
  t=${!v}; [ -n "$t" ] || continue
  for a in "" "--parser sany"; do
    cd "$ici/${f%/*}"
    timeout -k 5 120 "$t" $a --cleanfp --cache-dir "$w" "${f#*/}.tla" > "$w/log" 2>&1; rc=$?
    printf '%-10s %-9s %-24s code %-4s %s\n' "$f" $v "${a:-analyseur par defaut}" $rc \
      "$(grep -E 'obligations? (proved|failed)|Error:' "$w/log" | tail -1 | cut -c1-120)"
  done
done; done
