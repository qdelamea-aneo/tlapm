#!/bin/bash
# Rejoue les controles D.2 (sauf D.2.8), D.3.3 et D.3.7 de l'annexe D et garde les sorties dans ce dossier.
# usage : TLAPM=/chemin/tlapm AMONT=/chemin/tlapm-amont ./rejouer_d2.sh       (chemins absolus)
# DEPOT designe un autre depot que celui qui contient ce rapport.
ici=$(cd "$(dirname "$0")" && pwd); DEPOT=${DEPOT:-$ici/../../../../..}; cd "$DEPOT" || exit 1
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS
ex=examples/temporal_quantifiers
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
garder() {  # garder NOM DOSSIER COMMANDE...
  n=$1; d=$2; shift 2; t=$(date +%s.%N)
  (cd "$d" && "$@") > "$ici/$n.log" 2>&1; rc=$?
  printf '%-22s code %-3s %6.1f s  %s\n' "$n" $rc "$(echo "$(date +%s.%N) - $t" | bc)" "$(grep -E 'obligations? (proved|failed)|statements' "$ici/$n.log" | tail -1)"
}
{
garder quiz            $ex/6_combined "$TLAPM" --strict --cleanfp QuizRefine.tla
garder quiz-sany       $ex/6_combined "$TLAPM" --strict --cleanfp --parser sany QuizRefine.tla
rm -rf "$tmp/quiz-faux"; cp -r $ex/6_combined "$tmp/quiz-faux"
sed -i "s/x' > last/x' > 0/" "$tmp/quiz-faux"/QuizLow.tla
garder quiz-faux       "$tmp/quiz-faux" "$TLAPM" --cleanfp QuizRefine.tla
garder quiz-faux-sany  "$tmp/quiz-faux" "$TLAPM" --cleanfp --parser sany QuizRefine.tla
garder essai           "$ici" "$TLAPM" --cleanfp Essai.tla
garder faux-ici        test/soundness_tests "$TLAPM" --cleanfp theorem_cited_in_own_proof_time_stest.tla
garder faux-amont      test/soundness_tests "$AMONT" --cleanfp theorem_cited_in_own_proof_time_stest.tla
for f in library/Aux*_proofs.tla; do b=$(basename $f .tla); garder "bib-$b" library "$TLAPM" --strict --cleanfp $b.tla; done
garder bib-enonces     . python3 test/TOOLS/check_library_statements.py
garder bib-grep        . grep -nE 'AXIOM|ASSUMPTION' $(ls library/Aux*.tla)
garder negquiz         $ex/negative_controls "$TLAPM" --cleanfp -I ../6_combined NegQuiz.tla
garder ouvert          "$ici/../partie3/trous" "$TLAPM" --strict --cleanfp OuvertCapture.tla
garder ouvert-sany     "$ici/../partie3/trous" "$TLAPM" --strict --cleanfp --parser sany OuvertCapture.tla
garder sans-preuve        "$ici" "$TLAPM" --cleanfp SansPreuve.tla
garder sans-preuve-strict "$ici" "$TLAPM" --strict --cleanfp SansPreuve.tla
garder ouvert-amont    "$ici/../partie3/trous" "$AMONT" --cleanfp OuvertCapture.tla
# D.2.6 : chaque module, separement
cp -r "$ici/../confiance/modules" "$tmp"; m="$tmp/modules"
for f in Principal Lemmes Principal2 SansPreuve SousModule; do garder "module-$f" "$m" "$TLAPM" --strict --cleanfp $f.tla; done
rm -rf "$tmp/quiz"; cp -r $ex/6_combined "$tmp/quiz"
garder modules-quiz    "$tmp/quiz" bash -c 'for f in Quiz*.tla; do "$1" --strict --cleanfp "$f" > sortie 2>&1; echo "$? $f $(grep -E "obligations? (proved|failed)" sortie)"; done' - "$TLAPM"
# D.2.7 : un ancien resultat n'est pas repris
mkdir -p "$tmp/cache"; c="$ici/../confiance/cache"
cp "$c/niveau_avant.tla" "$tmp/cache/Cache.tla"; garder cache-avant "$tmp/cache" "$TLAPM" --cleanfp Cache.tla
cp "$c/niveau_apres.tla" "$tmp/cache/Cache.tla"; garder cache-apres "$tmp/cache" "$TLAPM" Cache.tla
garder cache-amont     . "$c/cache.sh" "$AMONT" leibniz
# D.3.7 : operateurs passes en argument
garder leibniz-vrais   test/fast/regression "$TLAPM" --strict --cleanfp leibniz_operator_parameter_test.tla
garder leibniz-faux    test/soundness_tests bash -c 'for f in leibniz_operator_parameter_*_stest.tla; do "$1" --cleanfp "$f" 2>&1 | grep -E "obligations? (proved|failed)"; done | sort | uniq -c' - "$TLAPM"
garder enonces         . python3 verified/temporal_quantifiers/tools/trusted_statements.py --short "$tmp/enonces.md"
} | tee "$ici/rejouer_d2.txt"
