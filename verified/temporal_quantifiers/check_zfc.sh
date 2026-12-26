#!/bin/bash
# Check the session TLA_EE_ZFC.  It needs the entry ZFC_in_HOL of the Archive of Formal Proofs, for the
# same release as Isabelle: AFP is the directory that contains the entry.
AFP=${AFP:-/home/user/isa/afp/thys}
export USER_HOME=${USER_HOME_ISABELLE:-/home/user/isa/user}
export ISABELLE_HOME_USER=$USER_HOME
cd "$(dirname "$(readlink -f "$0")")" || exit 1
exec "${ISABELLE:-/home/user/isa/Isabelle2025/bin/isabelle}" build -o threads=2 -d . -d "$AFP/ZFC_in_HOL" -D zfc "$@"
