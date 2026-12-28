#!/bin/bash
# TLC sur LockHS et sur deux variantes fausses, avec le modele publie LockHS.cfg (section 7.6).
# usage : COLLECTION=/chemin/tlaplus-Examples DEPOT=/chemin/depot-tlapm TLA2TOOLS=/chemin/tla2tools.jar ./tlc_variantes.sh
#   LockHSBad     dans le depot : le verrou n'est rendu que si h_turn = 2
#   LockHSAttente faite ici : le processus 2 ne demande le verrou que si h_turn = 2, donc apres un passage du processus 1
# Chaque module est execute deux fois : avec la detection des blocages (reglage par defaut de TLC), puis sans.
ici=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
pub=$COLLECTION/specifications/locks_auxiliary_vars; depot=$DEPOT/examples/temporal_quantifiers/8_published_locks
cp "$pub"/{Lock,LockHS,Peterson,Stuttering}.tla "$pub/LockHS.cfg" "$depot/LockHSBad.tla" "$t"
sed 's/MODULE LockHS /MODULE LockHSAttente /; s/^\(  \\\/ NoStutter(NoHistoryChange(l0(self))\))$/\1 \/\\ (self = 1 \\\/ h_turn = 2))/' "$pub/LockHS.tla" > "$t/LockHSAttente.tla"
[ "$(diff "$t/LockHS.tla" "$t/LockHSAttente.tla" | grep -c '^>')" = 2 ] || { echo "variante mal construite"; exit 1; }
cd "$t"
for m in LockHS LockHSBad LockHSAttente; do for o in "" -deadlock; do
  [ $m = LockHS ] || cp LockHS.cfg $m.cfg
  env -u JAVA_TOOL_OPTIONS -u _JAVA_OPTIONS java -Xmx500m -DTLA-Library="$DEPOT/library" -cp "$TLA2TOOLS" tlc2.TLC $o -workers 1 -noGenerateSpecTE \
    -metadir "$t/m" -config $m.cfg $m.tla 2>&1 | grep -E '^Error|^State|^/\\|No error|distinct states found' > "$ici/tlc-$m${o:+-sans-blocage}.log"
  printf '%-14s %-10s %s\n' $m "${o:-defaut}" "$(grep -E '^Error: D|No error|distinct' "$ici/tlc-$m${o:+-sans-blocage}.log" | tr '\n' ' ')"
done; done
