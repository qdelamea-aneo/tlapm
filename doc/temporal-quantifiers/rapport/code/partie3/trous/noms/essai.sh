#!/bin/bash
# ./essai.sh FICHIER.tla : amont, premiere version complete (« decrite » : 2cd28190) et version decrite par le rapport (« finale » : 7c583da4), avec les deux analyseurs, un tlapm a la fois.
# AMONT, DECRITE (2cd28190) et FINALE designent les trois executables (chemins absolus).
AMONT=${AMONT:?chemin du tlapm sans ce travail}; DECRITE=${DECRITE:?chemin du tlapm de 2cd28190}; FINALE=${FINALE:-tlapm}; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
cd "$(dirname "$0")"
mkdir -p out
for f in "$@"; do for v in amont decrite finale; do for a in defaut sany; do
  case $v in amont) t=$AMONT;; decrite) t=$DECRITE;; finale) t=$FINALE;; esac
  o=; [ $a = sany ] && o="--parser sany"
  l=out/${f%.tla}.$v.$a.log; c=$(mktemp -d)
  timeout 200 "$t" $o --toolbox 0 0 --cleanfp --cache-dir "$c" "$f" > "$l" 2>&1
  echo "code de retour: $?" >> "$l"; rm -rf "$c"
  echo "$f $v $a: $(grep -E 'obligations? (failed|proved)|^Error|Error:' "$l" | tail -2 | tr '\n' ' ')"
done; done; done
