#!/bin/bash
# usage: TLA2TOOLS=/path/to/tla2tools.jar tlc/run.sh Module
# Model checks tlc/Module.tla with tlc/Module.cfg, in a temporary directory.
# The published modules extend TLAPS, which is in the library of tlapm.
: "${TLA2TOOLS:?set TLA2TOOLS to the path of tla2tools.jar}"
here=$(cd "$(dirname "$0")" && pwd)
library=$(cd "$here/../../../../library" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/../*.tla "$here"/*.tla "$here/$1.cfg" "$work" && cd "$work" &&
java -XX:+UseParallelGC -DTLA-Library="$library" -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config "$1.cfg" "$1.tla"
