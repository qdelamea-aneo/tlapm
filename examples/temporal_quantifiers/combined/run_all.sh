#!/bin/bash
# usage: ./run_all.sh [-s]   checks every module (with -s: --parser sany); one line per module in results.txt
# Neg* modules must fail; the number of failures expected is the number of their theorems.
cd $(dirname $(readlink -f $0)); [ "$1" = -s ] && { S=-s; X=.sany; }
OUT=results$X.txt; : > $OUT
for m in ${M:-AuxKernel AuxHistory AuxHistoryT AuxProphecy AuxProphecyT AuxPredict AuxInsert AuxStutter AuxClock \
   AuxStutterSet AuxPredictT AuxStutterT AuxStutterSetT \
   MaxRefine TicketRefine CoinRefine SnapStep1 SnapStep2 SnapRefine DiskRefine DiskProps \
   NegMax NegTicket NegCoin NegSnap NegSnapScan NegDisk NegStutterSet}; do
  ./t.sh $S $m.tla > /dev/null
  r=$(grep -a "obligations\? \(failed\|proved\)" $m$X.log | tail -1 | sed 's/.*: //')
  case $m in Neg*) e="must fail: $(grep -c '^THEOREM' $m.tla)";; *) e="";; esac
  printf "%-16s %-32s %8s  %s\n" $m "${r:-NO RESULT}" "$(tail -1 $m$X.log)" "$e" >> $OUT
done
