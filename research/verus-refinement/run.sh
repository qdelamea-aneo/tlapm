#!/usr/bin/env bash
# Verus -> TLA+ refinement through the common SMT-LIB language.
#
#   VERUS=/path/to/verus TLAPM=/path/to/tlapm Z3=/path/to/z3 ./run.sh   # full chain
#   SKIP_GEN=1 Z3=/path/to/z3 ./run.sh       # reuse committed translations, check only
#
# 1. Verus translates counter.rs        -> smt/verus_logs/*.smt2   (verus --log-all)
# 2. TLAPS translates Counter.tla       -> smt/tlaps_logs/*.smt    (tlapm --debug=tempfiles)
# 3. export_*.py turn them into SMT theories with a small interface
#      smt/verus_theory.smt2  (V.is_state, V.Init, V.Next, V.x)
#      smt/tla_theory.smt2    (TLA.Init, TLA.Next, TLA.Int)
# 4. smt/refinement.smt2 (hand-written SMT: mapping + obligations) is checked by z3.
set -euo pipefail
cd "$(dirname "$0")"
Z3=${Z3:-z3}
if [ -z "${SKIP_GEN:-}" ]; then
  rm -rf /tmp/vlog
  (cd verus && "$VERUS" counter.rs --crate-type=lib --log-all --log-dir /tmp/vlog)
  cp '/tmp/vlog/t%plain.smt2'    smt/verus_logs/verus_plain.smt2
  cp '/tmp/vlog/t%temporal.smt2' smt/verus_logs/verus_temporal.smt2
  LIB=${TLAPS_LIB:-$(cd ../.. && pwd)/library}
  (cd tla && rm -rf .tlacache && "$TLAPM" -I "$LIB" --cleanfp Counter.tla)
  (cd tla && rm -rf .tlacache && { "$TLAPM" -I "$LIB" --cleanfp --debug=tempfiles CounterExport.tla >/dev/null 2>&1 || true; })
  d=tla/.tlacache/CounterExport.tlaps
  cp "$(grep -L IntPlus $d/*.smt | grep '\.smt$' | head -1)" smt/tlaps_logs/tlaps_Init.smt
  cp "$(grep -l IntPlus $d/*.smt | head -1)"                 smt/tlaps_logs/tlaps_Next.smt
fi
cd smt
python3 export_tla.py tlaps_logs/tlaps_Init.smt tlaps_logs/tlaps_Next.smt tla_theory.smt2
python3 export_verus.py verus_logs/verus_plain.smt2    counter verus_theory.smt2
python3 export_verus.py verus_logs/verus_temporal.smt2 counter verus_temporal_theory.smt2
echo "== refinement.smt2 (O1, O2, O3a, O3b, C1, C2, S)"
Z3="$Z3" ./check.sh
echo "== verus_temporal_link.smt2 (O4)"
mkdir -p out; cat verus_temporal_theory.smt2 verus_temporal_link.smt2 > out/o4.smt2
"$Z3" -T:120 out/o4.smt2
