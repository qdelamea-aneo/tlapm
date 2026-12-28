#!/bin/bash
# Les tests ajoutes, donnes a l'amont : AMONT=/chemin/tlapm ./go.sh DOSSIER
#   DOSSIER/t contient une copie de test/soundness_tests, DOSSIER/new la liste des fichiers ; resultats dans DOSSIER/res.txt.
S=${1:?dossier de travail}; : ${AMONT:?chemin du tlapm sans ce travail}
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS; cd $S/t; : > $S/res.txt
while read f; do
  out=$(timeout -k 5 60 $AMONT --cleanfp --cache-dir $S/cache $f 2>&1 </dev/null); rc=$?
  last=$(grep -E "obligations? (failed|proved)" <<<"$out" | tail -1)
  if grep -qE "obligations? failed" <<<"$out"; then v=refuse; elif [ $rc = 0 ] && grep -q proved <<<"$last"; then v=PROUVE; else v="autre($rc)"; fi
  echo "$f|$v|$last" >> $S/res.txt; rm -rf $S/cache
done < $S/new
echo fin >> $S/res.txt
