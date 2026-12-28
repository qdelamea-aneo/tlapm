#!/bin/bash
# cout.sh TLAPM DOSSIER MODULE FICHIER EXPRESSION_SED : preuve complete, puis une modification de FICHIER, puis nouvelle execution
ici=$(cd "$(dirname "$0")" && pwd); T=$1; w=$(mktemp -d); cp "$2"/*.tla "$w"; cd "$w"; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
r() { printf '  %-16s ' "$1"; shift; timeout -k 20 900 "$T" --toolbox 0 0 --threads 2 --stretch 3 "$@" > o 2>&1; python3 -I "$ici/compter.py" o; }
r "premiere fois" --cleanfp "$3.tla"
r "sans changement" "$3.tla"
cp "$4" avant; sed -i "$5" "$4"; diff avant "$4" | grep '^[<>]' | sed 's/^/    /'
r "apres" "$3.tla"
rm -rf "$w"
