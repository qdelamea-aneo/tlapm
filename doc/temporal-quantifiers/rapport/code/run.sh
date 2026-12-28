#!/bin/bash
# ./run.sh Fichier.tla [options de tlapm]     TLAPM peut designer un autre tlapm
# Lance les deux analyseurs, l'un apres l'autre, et affiche le compte des obligations.
T=${TLAPM:-tlapm}
cd "$(dirname "$0")"; f=$1; shift; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS; mkdir -p out
for a in "" "--parser sany"; do
  out=$(timeout 600 $T $a --cleanfp --toolbox 0 0 "$@" "$f" 2>&1)
  # chaque obligation donne un dernier etat ; avec --toolbox on compte les etats finaux
  p=$(awk '/@!!id:/{i=substr($0,7)} /@!!status:/{s[i]=substr($0,11)} END{for(k in s) if(s[k]=="proved"||s[k]=="trivial") n++; print n+0}' <<<"$out")
  t=$(awk '/@!!id:/{i=substr($0,7);s[i]=1} END{print length(s)}' <<<"$out")
  echo "$f  [${a:-analyseur par defaut}]  $p/$t prouvees"
  echo "$out" > "out/$(basename $f .tla)${a:+.sany}.txt"
done
