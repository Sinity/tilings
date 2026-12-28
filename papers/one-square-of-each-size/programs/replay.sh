#!/usr/bin/env bash
# Python 3 standard library and g++ with C++20. About half a minute; with --all up to three minutes.
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
python3 -I verify.py
python3 -I check.py
python3 -I check18.py
[ "${1-}" = --all ] && h=20 || h=12
python3 -I squares_check.py $h | tail -1
for p in weak certificates pa weak2 pb; do g++ -std=c++20 -O2 -o "$t/$p" $p.cc; done
"$t/weak" 19 300 1000000 | tee "$t/weak.out" | tail -4
"$t/certificates" 19 5000 "$t/pieces" | head -1
python3 -I write_pieces.py 19 "$t/pieces" "$t/lean" 10
(cd "$t/lean" && sha256sum -c) < CERTIFICATES.sha256
[ "${1-}" = --all ] || exit 0
"$t/pa" 20 > "$t/pa.out" & A=$!
"$t/weak2" 19 300 1000000 > "$t/weak2.out" & B=$!
"$t/pb" 20 > "$t/pb.out" & C=$!
wait $A; wait $B; wait $C
grep '^n' "$t/pb.out"
# separate programs must give the same numbers of arrangements
for p in weak:weak2 pa:pb; do
  cmp <(grep -o '^n = *[0-9]*: *[0-9]*' "$t/${p%:*}.out") <(grep -o '^n = *[0-9]*: *[0-9]*' "$t/${p#*:}.out")
done
echo "weak = weak2 and pa = pb"
