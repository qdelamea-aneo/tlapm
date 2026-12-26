#!/bin/bash
# Checks all the examples.
# usage: [TLAPM=path/to/tlapm] ./check.sh [tlapm options, for example --parser sany]
#
# Every module must be completely proved, except the modules Neg* : there,
# exactly one obligation must fail for each THEOREM, because it is false.
cd "$(dirname "$0")" || exit 1
tlapm=${TLAPM:-tlapm}
bad=0
include=()
for d in [1-7]_*; do include+=(-I "$PWD/$d"); done
for f in ${ONLY:-[1-7]_*/*.tla negative_controls/*.tla}; do
  grep -q "^THEOREM\|^LEMMA" "$f" || continue          # a specification
  start=$(date +%s)
  line=$(cd "$(dirname "$f")" && "$tlapm" --cleanfp "$@" "${include[@]}" "$(basename "$f")" 2>&1 |
         grep -E "obligations? (failed|proved)" | sort -r | tail -1)
  if [[ $f == negative_controls/* ]]
  then n=$(grep -c "^THEOREM" "$f"); want="$n/[0-9]+ obligations? failed"
  else want="All [0-9]+ obligations? proved"; fi
  if [[ $line =~ $want ]]; then verdict=ok; else verdict=BAD; bad=1; fi
  printf "%-3s  %-45s %4ds  %s\n" "$verdict" "$f" $(($(date +%s) - start)) "$line"
done
exit $bad
