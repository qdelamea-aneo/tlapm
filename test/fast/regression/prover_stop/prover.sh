#!/bin/sh
# A prover that ignores the signals which ask it to stop.
trap '' HUP TERM
sleep 97531 &
sleep 97531
