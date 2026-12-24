#!/usr/bin/env bash
# run.sh WORKFOLDER (with plantri, skel, cat.pkl): lists by skel, membership of real skeletons, comparison with brute.py
here=$(cd "$(dirname "$0")" && pwd); cd "$1"
gen(){ for v in $(seq $((($1+2)/3+2)) $(($1/2+1))); do ./plantri -pc2m3 -e$1 $v 2>/dev/null; done; }
for pm in 2,1 3,1 2,2 5,1 7,1; do P=${pm%,*}; X=${pm#*,}; M=$((P**X))
 for e in $(seq 9 17); do for v in $(seq $(((e+2)/3+2)) $((e/2+1))); do ./plantri -pc2m3 -e$e $v 2>/dev/null | ./skel $P $X 99 $([ $e -le 14 ] && echo 99 || echo -1) 2>/dev/null; done > raw.$M.$e; done; done
timeout 1500 python3 $here/test.py rects cat.pkl .
for M in 2 3 4 5 7; do for e in 10 11 12 13 14; do gen $e > g.$e; echo -n "edges $e "; timeout 300 python3 $here/brute.py $M 99 99 raw.$M.$e < g.$e 2>&1 | tail -1; echo; done; done
