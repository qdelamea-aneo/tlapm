#!/bin/bash
# Deux courts extraits d'exemples publies, avec les deux analyseurs (sections 7.6 et 18.5).
# usage : COLLECTION=... COMMUNITY=/chemin/CommunityModules ./tlapm_extraits.sh NOM /chemin/tlapm
#   lignes 171 a 174 d'EWD998_proof : l'obligation que la version decrite ne prouve pas est en 174:15
#   lignes 150 a 170 de LockHS : avec SANY, la version decrite s'arrete avant toute obligation
ici=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
cp "$COLLECTION"/specifications/{ewd998,locks_auxiliary_vars}/*.tla "$t"; cd "$t"
{
for x in "EWD998_proof 171 174" "LockHS 150 170"; do for p in "" "--parser sany"; do
  set -- "$1" "$2" $x
  "$2" $p -I "$COMMUNITY" --cleanfp --stretch 5 --threads 1 --toolbox $4 $5 $3.tla > log 2>&1; rc=$?
  echo "$3 $4-$5 [${p:-analyseur par defaut}] code $rc"
  awk '/@!!id:/{i=substr($0,7)} /@!!loc:/{l[i]=substr($0,8)} /@!!status:/{s[i]=substr($0,11)} END{for(k in s) print "   " l[k] "  " s[k]}' log | sort -u
  grep -m1 '^Error' log | sed 's/^/   /'
done; done; } | tee "$ici/tlapm-$1.txt"
