#!/usr/bin/env bash
# run.sh PLANTRI OUT [JOBS]: all plane graphs with V <= F and at most 24 edges, V by V, in parts. A finished part is not run again.
# Every part writes three files: p5 (KA=13 KB=11), p7 (KA=12 KB=12), count (graphs and rooted graphs). Nice 19.
set -e -o pipefail
here=$(cd "$(dirname "$0")" && pwd); export pl=$1 out=$2; jobs=${3:-2}; mkdir -p "$out"
b=$(mktemp -d); export b; trap 'rm -r -- "$b"' EXIT
g++ -O2 -std=c++20 -o "$b/graphtest" "$here/graphtest.cc"; g++ -O2 -std=c++20 -o "$b/rootsum" "$here/rootsum.cc"
part() { v=$1 r=$2 m=$3; n=$out/v$v-$r-$m; [ -e "$n.done" ] && return 0
  lo=$((2*v-2)); [ $v = 4 ] && lo=6
  "$pl" -pc2m3 -e$lo:24 $v $r/$m 2> "$n.plantri" | tee >("$b/graphtest" 5 13 11 > "$n.p5") >("$b/rootsum" > "$n.count") | "$b/graphtest" 7 12 12 > "$n.p7"
  # the two side processes may still be writing
  while ! [ -s "$n.p5" ] || ! [ -s "$n.count" ]; do sleep 0.2; done; sleep 0.5
  touch "$n.done"; echo "$n $(date +%T)"; }
export -f part
{ for v in 4 5 6 7 8 9 10; do echo $v 0 1; done; for r in $(seq 0 3); do echo 11 $r 4; done
  for r in $(seq 0 15); do echo 12 $r 16; done; for r in $(seq 0 63); do echo 13 $r 64; done; } | nice -n 19 xargs -P "$jobs" -L 1 bash -c 'part "$@"' _
