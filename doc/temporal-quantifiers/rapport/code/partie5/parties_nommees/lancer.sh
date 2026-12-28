#!/bin/bash
# Exemple de la section 18.2 : l'amont et la version decrite, avec les deux analyseurs.
# usage : lancer.sh DOSSIER_AMONT DOSSIER_VERSION   (chaque dossier contient bin/tlapm)
cd "$(dirname "$0")"; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
for v in amont decrite; do b=$1; [ $v = decrite ] && b=$2
 for p in default sany; do o=; [ $p = sany ] && o="--parser sany"; c=$(mktemp -d)
  timeout -k 5 120 $b/bin/tlapm --cleanfp --cache-dir $c $o Main.tla > $v.$p.log 2>&1 </dev/null; rc=$?; rm -rf $c
  echo "$v $p code=$rc $(grep -E 'obligations? (failed|proved)|rror' $v.$p.log | tail -1)"
 done; done
