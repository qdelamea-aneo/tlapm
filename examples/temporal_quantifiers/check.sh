#!/bin/bash
# Checks all the examples.
# usage: [TLAPM=path/to/tlapm] ./check.sh [tlapm options, for example --parser sany]
#
# Every module must be completely proved, except the modules Neg* : there,
# exactly one obligation must fail for each THEOREM, because it is false.
# The provers have five times their usual time for a module that must be proved,
# so that the verdict does not depend on the speed of the machine.  An option
# --stretch given to this script replaces this, for all modules.
cd "$(dirname "$0")" || exit 1
tlapm=${TLAPM:-tlapm}
bad=0
include=()
for d in [1-8]_*; do include+=(-I "$PWD/$d"); done
for f in ${ONLY:-[1-8]_*/*.tla negative_controls/*.tla}; do
  grep -q "^THEOREM\|^LEMMA" "$f" || continue          # a specification
  options=("$@")
  if [[ $f != negative_controls/* && $* != *--stretch* ]]; then options+=(--stretch 5); fi
  start=$(date +%s)
  line=$(cd "$(dirname "$f")" && "$tlapm" --cleanfp "${options[@]}" "${include[@]}" "$(basename "$f")" 2>&1 |
         grep -E "obligations? (failed|proved)" | sort -r | tail -1)
  if [[ $f == negative_controls/* ]]
  then n=$(grep -c "^THEOREM" "$f"); want="$n/[0-9]+ obligations? failed"
  else want="All [0-9]+ obligations? proved"; fi
  if [[ $line =~ $want ]]; then verdict=ok; else verdict=BAD; bad=1; fi
  printf "%-3s  %-45s %4ds  %s\n" "$verdict" "$f" $(($(date +%s) - start)) "$line"
done
exit $bad
