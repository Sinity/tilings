#!/usr/bin/env python3
"""Finite checks for "How different can the triangles of a tiling be?". Standard library, exact arithmetic.

Run beside the .tex source:  python3 -I check.py [triangles.tex]
The proofs do not depend on it, except for the constants that are recomputed here.
"""
import re
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, log
from pathlib import Path

here = Path(__file__).resolve().parent
tex = (Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent / "triangles.tex").read_text()

# ---- Section 2: condition (1) for the growth of one triangle, for all steps up to 5000
for M in (10 ** 4, 10 ** 6):
    for j in range(5001):
        logL = j * log(3) + log(M)
        # 82 (j + 1) L^0.01 + 1 <= L^0.97, compared by logarithms with room to spare
        assert log(83 * (j + 1)) + .01 * logL < .97 * logL - .1
for j in range(1, 40):                                     # a step triples the side; the areas add up
    L = 3 ** j
    assert L ** 2 + (2 * L) ** 2 + 2 * 2 * L ** 2 == (3 * L) ** 2

# ---- Section 3: the rhombus of side 65 and the count
A = {1, 4, 7, 8, 9, 10, 14, 15, 18, 32, 33, 65}
q = 30030
prime_to_q = [gcd(c, q) == 1 for c in range(q)]
assert sum(prime_to_q) == 5760
assert all(set(p for p in range(2, a + 1) if a % p == 0 and all(p % d for d in range(2, p))) <= {2, 3, 5, 7, 11, 13} for a in A)
W = 33 * 65 * q
counts = [(32, 33 * 65), (33, 32 * 65), (65, 32 * 33)]
for a, k in counts:
    assert a * k * q == 32 * W and k * q <= W              # a c <= N = 32 W y exactly for c <= k q y, inside the interval
total = 5760 * sum(k for _, k in counts) - 3
assert total == 30418557 and 69 * total > 32 * W
print("Section 3: 30418557 y >", "N / 69 with N =", 32 * W, "y")

# ---- Lemma 5: no double root. The proof's equations for all exponents up to 60
for al in range(-60, 61):
    for be in range(-60, 61):
        ga = -al - be
        if al == be == 0:
            continue
        d = (be - ga, ga - al, al - be)
        if 0 in d:                                         # then the cubic has only the root s = 0
            continue
        X, Y, Z = Q(d[0] ** 2, d[1] * d[2]), Q(d[1] ** 2, d[0] * d[2]), Q(d[2] ** 2, d[0] * d[1])
        assert X + Y + Z == 3 and al * X + be * Y + ga * Z == 0 and X * Y * Z == 1
        # |X|^be = |Y|^al and |X|^ga = |Z|^al would be needed; compare the exponents of all primes

        def vals(x):
            n, m, v = abs(x.numerator), x.denominator, {}
            for sign, t in ((1, n), (-1, m)):
                p = 2
                while t > 1:
                    while t % p == 0:
                        v[p] = v.get(p, 0) + sign; t //= p
                    p += 1
            return v
        vx, vy, vz = vals(X), vals(Y), vals(Z)
        P = set(vx) | set(vy) | set(vz)
        assert any(be * vx.get(p, 0) != al * vy.get(p, 0) or ga * vx.get(p, 0) != al * vz.get(p, 0) for p in P)
print("Lemma 5: exponents up to 60")

# ---- Figure 6: two finite parts of tilings, exactly three shared sides each
num = r"\((-?[0-9.]+),(-?[0-9.]+)\)"
fig = tex[tex.index(r"(33.825,-13.315)--(35.875,-13.315)") - 200:]
fig = fig[:fig.index(r"\end{tikzpicture}")]
tri = [[tuple(map(float, p)) for p in re.findall(num, line)] for line in fig.splitlines() if line.startswith(r"\filldraw")]
parts = [[t for t in tri if t[0][0] < 80], [t for t in tri if t[0][0] >= 80]]
sides = ([1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 21, 28], [1, 1, 1, 1, 2, 2, 2, 4, 4, 4, 8, 8, 8])
for part, unit, want in zip(parts, (2.05, 4.0), sides):
    x0, y0 = part[0][0]
    h = 3 ** .5 / 2
    T = []
    for t in part:
        pts = []
        for x, y in t:
            v = (y - y0) / unit / h
            u = (x - x0) / unit - v / 2
            assert abs(u - round(u)) < .01 and abs(v - round(v)) < .01
            pts.append((round(u), round(v)))
        n = {max(abs(a[0] - b[0]), abs(a[1] - b[1]), abs(a[0] + a[1] - b[0] - b[1])) for a, b in combinations(pts, 2)}
        assert len(n) == 1
        T.append((n.pop(), frozenset(pts)))
    assert sorted(n for n, _ in T) == want

    def cells(n, pts):
        u, v = min(p[0] for p in pts), min(p[1] for p in pts)
        up = (u, v) in pts
        if up:                                             # corners (u, v), (u + n, v), (u, v + n)
            return {(a, b, 0) for a in range(u, u + n) for b in range(v, v + n) if a + b < u + v + n} | \
                   {(a, b, 1) for a in range(u, u + n) for b in range(v, v + n) if a + b < u + v + n - 1}
        return {(a, b, 1) for a in range(u, u + n) for b in range(v, v + n) if a + b >= u + v + n - 1} | \
               {(a, b, 0) for a in range(u, u + n) for b in range(v, v + n) if a + b >= u + v + n}
    C = [cells(*t) for t in T]
    assert all(len(c) == n * n for c, (n, _) in zip(C, T))
    union = set().union(*C)
    assert len(union) == sum(map(len, C)), "overlap"
    assert sum(len(a & b) == 2 for (_, a), (_, b) in combinations(T, 2)) == 3
    # no hole near the first triangle
    assert all((a, b, s) in union for a in range(-1, 2) for b in range(-1, 2) for s in (0, 1))
print("Figure 6: no overlap, three shared sides in each part")

# ---- Section 6: the constants of the count, in units of N, with E repeated tiles
E = Q(1, 96)
U = 3 * E
bad = E + 2 * U
assert bad == 7 * E
T_all = 1 - Q(3, 2) * E                                    # V <= 3 E / 4
J = T_all - 3 * bad
assert J == 1 - Q(45, 2) * E
simple = 2 * J - 1
assert simple == 1 - 45 * E
assert Q(1, 2) - 3 * E == 1 - simple                       # equality exactly at 1/96
assert 2 * Q("29.6") + 2 * 82 > 180 and 2 * 81 + Q("29.6") > 180 and 180 - 98 == 82
print("Section 6: 1/96")
print("All checks passed.")
