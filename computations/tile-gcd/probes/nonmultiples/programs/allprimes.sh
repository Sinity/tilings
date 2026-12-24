#!/usr/bin/env bash
# allprimes.sh OUT: all runs of allprimes, smallest first, with running times. About 6 minutes, below 100 MB.
set -e
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; bin=$(mktemp); trap 'rm -f "$bin"' EXIT
g++ -std=c++20 -O2 -o "$bin" "$here/allprimes.cc"
for mode in 0 1; do for k in $(seq 4 14); do
  if [ $mode = 1 ] && [ $k -lt 8 ]; then continue; fi
  s=$(date +%s.%N); "$bin" $k $mode > "$1/k$k-mode$mode.txt"
  echo "k=$k mode=$mode seconds $(echo "$(date +%s.%N) - $s" | bc) $(tail -1 "$1/k$k-mode$mode.txt")"
done; done | tee "$1/summary.txt"
