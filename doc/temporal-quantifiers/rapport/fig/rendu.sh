#!/bin/bash
# Rend chaque SVG en PNG dans DOSSIER, pour le regarder :  ./rendu.sh DOSSIER [fichiers]
case $1 in /*) d=$1;; *) d=$PWD/$1;; esac; cd "$(dirname "$0")"; shift; mkdir -p "$d"
for f in ${@:-*.svg}; do
  read w h < <(sed -n 's/.*<svg[^>]*width="\([0-9]*\)" height="\([0-9]*\)".*/\1 \2/p' "$f" | head -1)
  ${CHROME:-google-chrome} --headless --no-sandbox --disable-gpu --disable-background-networking --disable-component-update --no-first-run --hide-scrollbars --force-device-scale-factor=2 --window-size=$w,$h --screenshot="$d/${f%.svg}.png" "file://$PWD/$f" >/dev/null 2>&1
done
