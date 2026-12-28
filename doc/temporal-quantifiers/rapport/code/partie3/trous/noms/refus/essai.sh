#!/bin/bash
# ./essai.sh : les constructions refusees (section 10.6.4), avec l'amont et la version finale, deux analyseurs, un tlapm a la fois.
# AMONT et FINALE designent les deux executables (chemins absolus).
AMONT=${AMONT:?chemin du tlapm sans ce travail}; FINALE=${FINALE:-tlapm}; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
cd "$(dirname "$0")"; mkdir -p out
for f in DeuxK Pas PartieEnabled DeuxConstantesInstance SousModuleOuFichier; do for v in amont finale; do for a in defaut sany; do
  t=$FINALE; [ $v = amont ] && t=$AMONT; o=; [ $a = sany ] && o="--parser sany"
  l=out/$f.$v.$a.log; c=$(mktemp -d)
  timeout 200 "$t" $o --cleanfp --cache-dir "$c" $f.tla > "$l" 2>&1; rm -rf "$c"
  echo "$f $v $a: $(grep -E 'obligations? (failed|proved)|rror|mbiguous|not supported|declare|stands|supported' "$l" | grep -v 'Called\|file "src' | head -3 | tr '\n' ' ' | cut -c1-420)"
done; done; done
