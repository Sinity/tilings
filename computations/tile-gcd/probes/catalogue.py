"""Smallest numbers of nonmultiples of small primes in Anderson's catalogues.

Usage: python3 catalogue.py FILE...   (table-code files from squaring.net,
one square per line: order, width, height, sides, '*', identifier).
For each prime p and each case (p | side, p does not divide side) this prints the
least number of sides not divisible by p. For p = 2 it also checks the gcd left
after deleting the odd sides whenever there are exactly eight of them.
Upper bounds only: a catalogue proves no lower bound. Not used by Lean.
"""
import sys
from math import gcd
from functools import reduce

PRIMES = (2, 3, 5, 7, 11, 13)
best, seen, eight = {}, set(), {}
for name in sys.argv[1:]:
    for line in open(name, encoding="latin-1"):
        head = line.split("*")[0].split()
        if len(head) < 4 or not all(t.isdigit() for t in head):
            continue
        order, w, h, *s = map(int, head)
        if order != len(s) or w != h or sum(a * a for a in s) != w * h or len(set(s)) != order:
            continue
        g = reduce(gcd, s)
        key = tuple(a // g for a in s)
        if key in seen:
            continue
        seen.add(key)
        n = w // g
        for p in PRIMES:
            k = sum(a % p != 0 for a in key)
            c = (p, n % p == 0)
            if k < best.get(c, (10**9,))[0]:
                best[c] = (k, order, n)
            if k <= 8:
                rest = reduce(gcd, [a for a in key if a % p == 0])
                eight[p, k, rest] = eight.get((p, k, rest), 0) + 1
print(len(seen), "distinct perfect squared squares")
for (p, d), (k, order, n) in sorted(best.items()):
    print(f"p={p:2} {'p | n    ' if d else 'p not | n'} minimum {k:2}  (order {order}, side {n})")
print("at most eight nonmultiples, (prime, count, remaining gcd): number", eight)
