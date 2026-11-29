#!/usr/bin/env bash
# Assemble  verus_theory.smt2 + tla_theory.smt2 + refinement.smt2  and run z3.
#   ./check.sh [verus_theory.smt2] [tla_theory.smt2]
set -euo pipefail
cd "$(dirname "$0")"
V=${1:-verus_theory.smt2}; T=${2:-tla_theory.smt2}
mkdir -p out
cat "$V" "$T" refinement.smt2 > out/all.smt2
"${Z3:-z3}" -T:120 out/all.smt2
