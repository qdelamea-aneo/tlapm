#!/bin/bash
# usage: t.sh [-s] File.tla  : run tlapm (one parser), print failures and summary
P=""; [ "$1" = -s ] && { P="--parser sany"; shift; }
cd $(dirname $(readlink -f $1)); F=$(basename $1)
/usr/bin/time -f "%es" timeout 580 /home/user/ee-work/run-int/tlapm --cleanfp --toolbox ${R:-0 0} --threads 2 $P $F > ${F%.tla}${P:+.sany}.log 2>&1
L=${F%.tla}.log; [ "$P" ] && L=${F%.tla}.sany.log
grep -a -A1 "^File.*line" $L | grep -v "^--" | cut -c1-200 | grep -v "^File.*[0-9] *:$" | grep -v -i "auto-exp\|Instancing" | head -${N:-24}
grep -a "INFO\|rror" $L | grep -a -v "Auto-exp\|Could not prove\|failed\|backend errors" | sort -u| head -8
tail -1 $L
