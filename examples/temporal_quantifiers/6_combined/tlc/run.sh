#!/bin/bash
# usage: tlc/run.sh Module   (model checks tlc/Module.tla with tlc/Module.cfg, 2 workers)
D=$(dirname $(readlink -f $0)); W=$(mktemp -d); cp $D/../*.tla $D/*.tla $W; rm -f $W/Aux*.tla
C=${2:-$1}; cp $D/$C.cfg $W; cd $W
env -u JAVA_TOOL_OPTIONS timeout ${T:-110} java -Xmx3g -XX:+UseParallelGC -cp /home/user/tlapm/_build/install/default/lib/tlapm/backends/bin/tla2tools.jar tlc2.TLC -workers 2 -metadir $W/m -config $C.cfg $1.tla > $D/$C.out 2>&1
grep -v "^Semantic\|^Parsing\|^Starting\|^TLC2\|^Running" $D/$C.out | grep -i "error\|violated\|states found\|finished\|No error\|depth\|implied" | head -12
rm -rf $W
