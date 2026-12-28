#!/bin/bash
# cache.sh TLAPM CAS [OPTIONS] : prouve CAS_avant.tla, remplace le fichier par CAS_apres.tla,
# recommence avec les resultats enregistres, puis sans eux (--cleanfp)
ici=$(cd "$(dirname "$0")" && pwd); T=$1; c=$2; shift 2; w=$(mktemp -d); cd "$w"; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
r() { printf '  %-36s ' "$1"; shift; timeout -k 20 200 "$T" --toolbox 0 0 --threads 1 "$@" Cache.tla > o 2>&1
      grep -E 'obligations? (proved|failed)' o | tail -1; }
echo "$c $*"
cp "$ici/${c}_avant.tla" Cache.tla; r "avant" "$@"
cp "$ici/${c}_apres.tla" Cache.tla; r "apres, resultats gardes" "$@"
r "apres, avec --cleanfp" --cleanfp "$@"
rm -rf "$w"
