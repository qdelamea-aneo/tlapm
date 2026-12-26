#!/bin/bash
# Usage: AFP=DIRECTORY check_zfc.sh [options of `isabelle build`]
# Checks the session TLA_EE_ZFC. DIRECTORY contains the entry ZFC_in_HOL of the Archive of Formal Proofs,
# in the version for the same release of Isabelle. The program `isabelle` is searched as in check.sh.
cd "$(dirname "$(readlink -f "$0")")" || exit 1
export PATH="${ISABELLE_HOME:+$ISABELLE_HOME/bin:}$PATH"
tools/trusted_statements.py --check || exit 1
exec isabelle build -o threads=2 -d . -d "${AFP:?the directory of the entry ZFC_in_HOL}/ZFC_in_HOL" -D zfc "$@"
