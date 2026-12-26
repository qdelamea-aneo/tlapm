#!/bin/bash
# compare.sh OUT File.tla...: run the prototype on copies of the files; one line per rule obligation in OUT:
#   location | rule | e_tquant.ml | verified checker | seconds
R=$(dirname "$(readlink -f "$0")")/run; OUT=$(readlink -f "$1"); shift
for f in "$@"; do
  ( cd "$(dirname "$f")" && TQCMP=$OUT timeout 100 env -u JAVA_TOOL_OPTIONS -u _JAVA_OPTIONS "$R/bin/tlapm" --cleanfp --threads 1 --stretch 0.02 $TLAPM_ARGS "$(basename "$f")" ) >"$f.cmplog" 2>&1
  c=$?; [ $c = 124 ] && echo "TIMEOUT $f"
done
