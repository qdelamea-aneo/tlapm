#!/bin/bash
# Usage: check.sh [options of `isabelle build`]
# Checks the sessions TLA_EE, TLA_EE_Checker and TLA_EE_Proofs.
# check_zfc.sh checks TLA_EE_ZFC, which needs an entry of the Archive of Formal Proofs.
# The program `isabelle` (Isabelle2025) is searched in $ISABELLE_HOME/bin and in the PATH.
# TO is the time limit of one session, in seconds.
cd "$(dirname "$(readlink -f "$0")")" || exit 1
export PATH="${ISABELLE_HOME:+$ISABELLE_HOME/bin:}$PATH"
exec isabelle build -o threads=2 -o timeout="${TO:-600}" -D . "$@"
