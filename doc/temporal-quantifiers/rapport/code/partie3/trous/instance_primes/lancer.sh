#!/bin/bash
# Huit theoremes faux (section F.4.1), avec les deux versions et les deux analyseurs.
# AMONT et DECRITE designent les deux executables.  usage : ./lancer.sh   (ecrit resultats.txt)
AMONT=${AMONT:?chemin du tlapm sans ce travail}; DECRITE=${DECRITE:-tlapm}
cd "$(dirname "$0")" || exit 1; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for f in *_stest.tla; do for v in amont decrite; do for a in defaut sany; do
  x=$DECRITE; [ $v = amont ] && x=$AMONT; o=; [ $a = sany ] && o="--parser sany"
  setsid -w timeout 200 "$x" $o --cleanfp --cache-dir "$t" "$f" > "$t/log" 2>&1        # tlapm arrete son groupe de processus
  printf '%-54s %-8s %-7s %s\n' "${f%.tla}" $v $a "$(grep -hE 'obligations? (proved|failed)|^Error' "$t/log" | tail -1 | cut -c1-80)"
done; done; done | tee resultats.txt
