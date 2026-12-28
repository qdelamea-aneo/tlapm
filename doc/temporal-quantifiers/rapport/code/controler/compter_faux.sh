#!/bin/bash
# Compte les theoremes faux qu'un tlapm prouve entierement, parmi les fichiers *_stest.tla du depot.
# usage, depuis la racine du depot de la version decrite :
#   compter_faux.sh /chemin/absolu/vers/tlapm [RESULTATS] [-- options de tlapm, par exemple --parser sany]
# Variables : JOBS (fichiers en parallele, 2 par defaut), DELAI (secondes par fichier, 60 par defaut).
# RESULTATS recoit une ligne "fichier|verdict|derniere ligne utile" par fichier.
# Verdicts : PROUVE (theoreme faux accepte), refuse, autre(code) (lecture impossible, arret, delai depasse).
tlapm=$1; res=${2:-compter_faux.txt}; shift $(($# < 2 ? $# : 2)); [ "$1" = "--" ] && shift
[ -x "$tlapm" ] || { echo "executable introuvable : $tlapm"; exit 2; }
[ -d test/soundness_tests ] || { echo "a lancer depuis la racine du depot"; exit 2; }
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
case $res in /*) ;; *) res=$PWD/$res ;; esac
cache=$(mktemp -d); trap 'rm -rf "$cache"' EXIT
export tlapm cache; export delai=${DELAI:-60}
un() {
  f=$1; shift
  out=$(timeout -k 5 "$delai" "$tlapm" "$@" --cleanfp --cache-dir "$cache/$f" "$f" 2>&1 </dev/null); rc=$?
  last=$(grep -E "obligations? (failed|proved)" <<<"$out" | tail -1)
  if grep -qE "obligations? failed" <<<"$out"; then v=refuse
  elif [ $rc = 0 ] && grep -q proved <<<"$last"; then v=PROUVE
  else v="autre($rc)"; fi
  echo "$f|$v|$last"
}
export -f un
(cd test/soundness_tests && ls *_stest.tla | xargs -P "${JOBS:-2}" -I{} bash -c 'un "$@"' _ {} "$@") | sort > "$res"
echo "fichiers : $(wc -l < "$res")   theoremes faux entierement prouves : $(grep -c '|PROUVE|' "$res")"
