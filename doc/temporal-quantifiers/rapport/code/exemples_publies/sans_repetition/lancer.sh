#!/bin/bash
# Les preuves de LockHSExists et de LockPetersonEquiv, ou les theoremes publies sont cites au lieu d'etre prouves de nouveau (annexe G.13).
# Les modules publies (Lock, LockHS, Peterson, Stuttering) sont lus dans le depot.   usage : lancer.sh > resultats.txt
T=${TLAPM:-tlapm}
cd "$(dirname "$0")"; unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
P=${PUBLIES:-$(git rev-parse --show-toplevel)/examples/temporal_quantifiers/8_published_locks}; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cp "$P"/{Lock,LockHS,Peterson,Stuttering}.tla LockHSExists.tla LockPetersonEquiv.tla "$W"; cd "$W"
for f in LockHSExists LockPetersonEquiv; do for a in "" "--parser sany"; do
  echo "$f [${a:-analyseur par defaut}] $(timeout 300 $T $a --stretch 3 --cleanfp $f.tla 2>&1 | grep 'All .* proved\|obligations\? failed')"
done; done
