#!/bin/bash
# build.sh: make tree/ (a copy of the sources of /home/user/tlapm, HEAD), insert the prototype, build it, and
# make run/ with backends that always fail: only the rules for \EE and \AA are of interest here.
set -e
cd "$(dirname "$(readlink -f "$0")")"
mkdir -p tree run/bin run/lib/tlapm/backends/bin
git -C /home/user/tlapm archive HEAD src library tools doc/web test/resources deps dune dune-project tlapm.opam Makefile | tar x -C tree
python3 -I apply.py tree
eval $(opam env --switch=tlapm)
(cd tree && dune build -j 2 src/tlapm.exe)
cp -f tree/_build/default/src/tlapm.exe run/bin/tlapm
ln -sfn /home/user/tlapm/library run/lib/tlapm/stdlib
B=run/lib/tlapm/backends/bin
for t in ls4 ptl_to_trp z3; do printf '#!/bin/sh\nexit 1\n' > $B/$t; chmod +x $B/$t; done
printf '#!/bin/sh\necho "zenon version 0.8.0 [e0] 2010-01-01"\n' > $B/zenon; chmod +x $B/zenon
ln -sfn /home/user/tlapm/_build/default/deps/tla2tools.jar/tla2tools.jar $B/tla2tools.jar
echo "use: compare.sh OUT File.tla ...   (on copies: tlapm writes next to the files)"
