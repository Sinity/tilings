#!/usr/bin/env bash
# plan.sh: writes TileGcdTen/Zero*.lean and TileGcdTen/One*.lean again.
cd "$(dirname "$0")/../../.." && exec lake env lean computations/tile-gcd/scripts/Plan.lean
