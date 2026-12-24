#!/usr/bin/env bash
# run-seven.sh PLANTRI SKEL OUT [JOBS]: the author's skel.cc and check.py for p = 7, 7 | n, k <= 13 (KA=13 KB=-1), same parts as run.sh.
set -e -o pipefail
here=$(cd "$(dirname "$0")" && pwd); export here pl=$1 sk=$2 out=$3; jobs=${4:-3}; mkdir -p "$out"
part() { v=$1 r=$2 m=$3; n=$out/v$v-$r-$m; [ -e "$n.txt" ] && return 0; lo=$((2*v-2)); [ $v = 4 ] && lo=6
  "$pl" -pc2m3 -e$lo:24 $v $r/$m 2>/dev/null | "$sk" 7 1 13 -1 > "$n.raw" 2> "$n.err"
  python3 "$here/../programs/check.py" 7 < "$n.raw" > "$n.open" 2> "$n.sum"; { cat "$n.err" "$n.sum"; echo "raw $(wc -l < "$n.raw") open $(wc -l < "$n.open")"; } > "$n.txt"; rm "$n.raw" "$n.err" "$n.sum" "$n.open"; }
export -f part
{ for v in 4 5 6 7 8 9 10; do echo $v 0 1; done; for r in $(seq 0 3); do echo 11 $r 4; done
  for r in $(seq 0 15); do echo 12 $r 16; done; for r in $(seq 0 63); do echo 13 $r 64; done; } | nice -n 19 xargs -P "$jobs" -L 1 bash -c 'part "$@"' _
