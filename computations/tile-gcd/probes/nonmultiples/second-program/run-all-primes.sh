#!/usr/bin/env bash
# run-all-primes.sh PLANTRI OUT [JOBS]: allgraph 13 12 on the same parts as run.sh. A finished part is not run again. Nice 19.
set -e -o pipefail
here=$(cd "$(dirname "$0")" && pwd); export pl=$1 out=$2; jobs=${3:-2}; mkdir -p "$out"
b=$(mktemp -d); export b; trap 'rm -r -- "$b"' EXIT
g++ -O2 -std=c++20 -w -o "$b/allgraph" "$here/allgraph.cc"
part() { v=$1 r=$2 m=$3; n=$out/v$v-$r-$m; [ -e "$n.txt" ] && return 0; lo=$((2*v-2)); [ $v = 4 ] && lo=6
  "$pl" -pc2m3 -e$lo:24 $v $r/$m 2>/dev/null | "$b/allgraph" 13 12 > "$n.tmp"; mv "$n.tmp" "$n.txt"; echo "$n $(date +%T)"; }
export -f part
{ for v in 4 5 6 7 8 9 10; do echo $v 0 1; done; for r in $(seq 0 3); do echo 11 $r 4; done
  for r in $(seq 0 15); do echo 12 $r 16; done; for r in $(seq 0 63); do echo 13 $r 64; done; } | nice -n 19 xargs -P "$jobs" -L 1 bash -c 'part "$@"' _
