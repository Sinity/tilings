#!/usr/bin/env bash
# go.sh PLANTRI SKEL conn emin emax P X KA KB  -> cands.<m>.<conn>.<e> (survivors of check.py) ; summary on stdout. run in a scratch folder
t=$(mktemp -d); trap "rm -r $t" EXIT
here=$(cd "$(dirname "$0")" && pwd); pl=$1; sk=$2; C=$3; m=$(( $6**$7 ))
for e in $(seq $4 $5); do
  for v in $(seq $(( (e+2)/3+2 )) $(( e/2+1 ))); do $pl -p$C -e$e $v 2>/dev/null | $sk $6 $7 $8 $9 2>>err.$m; done > $t/raw
  python3 $here/check.py $m < $t/raw > cands.$m.$C.$e 2> $t/sum
  echo "m=$m $C edges $e raw $(wc -l < $t/raw): $(grep -E 'lift|real' $t/sum | tr '\n' ' ')"
done
