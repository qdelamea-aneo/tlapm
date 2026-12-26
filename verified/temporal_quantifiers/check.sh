#!/bin/bash
# Check the session.  ISABELLE_HOME_USER alone is overwritten by etc/settings of
# Isabelle2025; USER_HOME is what really moves the user directory.
export USER_HOME=/home/user/isa/user ISABELLE_HOME_USER=/home/user/isa/user
cd "$(dirname "$(readlink -f "$0")")"
exec /home/user/isa/Isabelle2025/bin/isabelle build -o threads=2 -o timeout=${TO:-180} -D . "$@"
