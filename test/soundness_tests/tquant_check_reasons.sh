#!/bin/sh
# Checks that every tquant_*_stest.tla fails for the intended reason: the
# number of obligations that finally fail and the reason of one of them
# must be as listed in tquant_reasons.txt.
#
# usage: tquant_check_reasons.sh <tlapm command>
#   e.g. tquant_check_reasons.sh "tlapm -I ../../library"
# Run it from the directory test/soundness_tests. With SANY
# (TLAPM_PARSER_BACKEND=sany), a test that has a line "sany-rejects: MESSAGE"
# may be rejected by SANY with this message instead: "sany" is printed.
TLAPM=${1:-tlapm}
status=0
for f in tquant_*_stest.tla; do
  line=`grep "^$f|" tquant_reasons.txt`
  if [ -z "$line" ]; then
    echo "MISSING in tquant_reasons.txt: $f"; status=1; continue
  fi
  count=`echo "$line" | cut -d'|' -f2`
  regexp=`echo "$line" | cut -d'|' -f3-`
  out=`echo | $TLAPM --toolbox 0 0 --nofp $f 2>&1`
  rejects=`sed -n 's/^sany-rejects: //p' $f`
  if [ "$TLAPM_PARSER_BACKEND" = sany ] && [ -n "$rejects" ] \
     && echo "$out" | grep -qF -- "$rejects"; then
    echo "sany $f"; continue
  fi
  # the records of the obligations that are never proved, on one line each
  failed=`echo "$out" | awk 'BEGIN { RS = "@!!END" ; FS = "\n" }
    /@!!status:(proved|trivial)/ { for (i = 1; i <= NF; i++) if ($i ~ /^@!!loc:/) ok[$i] = 1 }
    /@!!status:failed/ { for (i = 1; i <= NF; i++) if ($i ~ /^@!!loc:/) {
         rec = $0; gsub(/\n/, " ", rec); bad[$i] = bad[$i] " " rec } }
    END { for (l in bad) if (!(l in ok)) print bad[l] }'`
  n=`echo "$failed" | grep -c "status:failed"`
  if [ "$n" != "$count" ]; then
    echo "FAIL $f: $n obligations fail, expected $count"; status=1
  elif echo "$failed" | grep -q -e "$regexp"; then
    echo "ok   $f"
  else
    echo "FAIL $f: no failed obligation has a reason matching: $regexp"; status=1
  fi
done
exit $status
