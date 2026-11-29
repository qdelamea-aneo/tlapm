#!/usr/bin/env bash
# End-to-end reproduction of the Verus -> TLA+ refinement experiments.
#   VERUS=/path/to/verus  TLAPM=/path/to/tlapm  Z3=/path/to/z3 (4.16)  ./run.sh
# With SKIP_GEN=1, reuse the committed SMT files (smt/verus_logs, smt/tlaps_*.smt)
# and only run the linking steps (needs python3 + z3).
set -euo pipefail
cd "$(dirname "$0")"
Z3=${Z3:-z3}
if [ -z "${SKIP_GEN:-}" ]; then
  # 1. Verus: verify and dump SMT
  rm -rf /tmp/vlog
  (cd verus && "$VERUS" counter.rs --crate-type=lib --log-all --log-dir /tmp/vlog)
  cp '/tmp/vlog/t%plain.smt2'    smt/verus_logs/verus_plain.smt2
  cp '/tmp/vlog/t%sm.smt2'       smt/verus_logs/verus_sm.smt2
  cp '/tmp/vlog/t%temporal.smt2' smt/verus_logs/verus_temporal.smt2
  # 2. TLAPS: prove what it can, keep the SMT obligations
  (cd tla && rm -rf .tlacache && "$TLAPM" -I "${TLAPS_LIB:-../../../library}" --cleanfp Counter.tla)
  (cd tla && rm -rf .tlacache && { "$TLAPM" -I "${TLAPS_LIB:-../../../library}" --cleanfp --debug=tempfiles CounterRefinement.tla || true; })
  d=tla/.tlacache/CounterRefinement.tlaps
  cp "$(grep -l 'VInit__ smt__VARIABLE__s__) smt__TLA____Tt__Idv)' $d/*.smt | xargs grep -l 'Cast__Int 0' | head -1)" smt/tlaps_O1_init.smt
  cp "$(grep -l 'IntPlus (smt__CONSTANT__VX__' $d/*.smt | head -1)" smt/tlaps_O2_next.smt
fi
cd smt; mkdir -p out
P='fuel%counter!t%sm.t%CounterSM.impl&%4'
echo "== E1: plain spec fns, O1/O2";            for o in O1_init O2_next; do python3 link.py verus_logs/verus_plain.smt2 tlaps_$o.smt plain out/plain_$o.smt2 --z3 "$Z3"; done
echo "== E2: VerusSync, no reveal";             for o in O1_init O2_next; do python3 link.py verus_logs/verus_sm.smt2 tlaps_$o.smt sm out/sm_noreveal_$o.smt2 --z3 "$Z3"; done
echo "== E2: VerusSync, reveal opaque fns";     for o in O1_init O2_next; do python3 link.py verus_logs/verus_sm.smt2 tlaps_$o.smt sm out/sm_reveal_$o.smt2 --z3 "$Z3" --reveal "$P.init." --reveal "$P.init_by." --reveal "$P.next." --reveal "$P.next_by."; done
echo "== E3: direct temporal, with hint";       python3 temporal_link.py verus_logs/verus_temporal.smt2 tlaps_O1_init.smt tlaps_O2_next.smt out/temporal_hint.smt2 --z3 "$Z3"
echo "== E3: direct temporal, no hint";         python3 temporal_link.py verus_logs/verus_temporal.smt2 tlaps_O1_init.smt tlaps_O2_next.smt out/temporal_nohint.smt2 --z3 "$Z3" --no-hint
