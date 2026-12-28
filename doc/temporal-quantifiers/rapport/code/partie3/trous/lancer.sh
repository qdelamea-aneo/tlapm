#!/bin/bash
# ./lancer.sh     Lance les cinq fichiers avec le tlapm d'amont et avec le tlapm corrige, deux analyseurs.
# AMONT et CORRIGE designent les deux executables (chemins absolus).  Les sorties sont dans FICHIER.VERSION.ANALYSEUR.log.
AMONT=${AMONT:?chemin du tlapm sans ce travail}; CORRIGE=${CORRIGE:-tlapm}; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
cd "$(dirname "$0")"
for f in Trou*.tla Ouvert*.tla; do for v in amont corrige; do for a in defaut sany; do
  t=$CORRIGE; [ $v = amont ] && t=$AMONT; o=; [ $a = sany ] && o="--parser sany"
  timeout 200 $t $o --cleanfp --cache-dir "$(mktemp -d)" $f > ${f%.tla}.$v.$a.log 2>&1
  echo "$f $v $a: $(grep -E 'obligations? (failed|proved)|instantiating' ${f%.tla}.$v.$a.log | tail -1)"
done; done; done
# Deux defauts qui demandent plusieurs modules, prouves par 2cd28190 et refuses par la version decrite : OuvertLocal (~Inv) et OuvertTrace (FALSE).
# L'amont n'a pas la bibliotheque Aux : OuvertTrace n'est lance qu'avec le tlapm corrige.
ici=$PWD
for f in OuvertLocal/OuvertLocal.tla OuvertTrace/Main.tla; do for v in amont corrige; do for a in defaut sany; do
  n=${f%%/*}; [ $n.$v = OuvertTrace.amont ] && continue
  t=$CORRIGE; [ $v = amont ] && t=$AMONT; o=; [ $a = sany ] && o="--parser sany"
  (cd $n; timeout 200 $t $o --cleanfp --cache-dir "$(mktemp -d)" $(basename $f) > "$ici/$n.$v.$a.log" 2>&1)
  echo "$f $v $a: $(grep -E 'obligations? (failed|proved)' $n.$v.$a.log | tail -1)"
done; done; done
