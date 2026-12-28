#!/usr/bin/env python3
"""Finite checks for "One square of each size". Standard library, exact integers and fractions.

Run beside the .tex source:  python3 -I check.py [one-square-of-each-size.tex]
The proofs do not depend on it, except for the drawings and the constants that are recomputed here.
"""
import re
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

here = Path(__file__).resolve().parent
tex = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent / "one-square-of-each-size.tex"


def tiles(pieces, w, h):
    """pieces (x, y, a, b) lie in the w by h board, have its area and do not overlap."""
    assert all(a > 0 and b > 0 and 0 <= x and 0 <= y and x + a <= w and y + b <= h for x, y, a, b in pieces)
    assert sum(a * b for _, _, a, b in pieces) == w * h
    live = []
    for x, y, a, b in sorted(pieces):
        live = [p for p in live if p[0] + p[2] > x]
        assert all(y + b <= q or q + d <= y for _, q, _, d in live), "overlap"
        live.append((x, y, a, b))


# ---- Lemma 8, the grid block
def block(k, D, T, L0):
    s = {(u, v): L0 + D * ((k - 1 - u) * k + v if (u + v) % 2 == 0 else (k - 1 - v) * k + k - 1 - u)
         for u in range(k) for v in range(k)}
    assert sorted(s.values()) == [L0 + D * i for i in range(k * k)]
    X = {(0, 0): 8 * D * T}
    for v in range(k):
        for u in range(k):
            X[u + 1, v] = X[u, v] + s[u, v]
        if v + 1 < k:
            c = 0 if v % 2 else 1                                       # c + v odd
            X[0, v + 1] = X[c, v] - sum(s[i, v + 1] for i in range(c))
    Y = {(0, 0): 8 * D * T}
    for u in range(k):
        for v in range(k):
            Y[u, v + 1] = Y[u, v] + s[u, v]
        if u + 1 < k:
            c = u % 2                                                   # u + c even
            Y[u + 1, 0] = Y[u, c] - sum(s[u + 1, i] for i in range(c))
    for u in range(k + 1):
        for v in range(k):
            assert abs(X[u, v] - 8 * D * T - u * L0) <= 2 * D * T and abs(Y[v, u] - 8 * D * T - u * L0) <= 2 * D * T
    B = k * L0 + 16 * D * T
    squares = [(X[c], Y[c], s[c], s[c]) for c in s]
    e = k - 1
    rects = []
    for i in range(k):
        rects += [(X[i, 0], 0, s[i, 0], Y[i, 0]), (X[i, e], Y[i, k], s[i, e], B - Y[i, k]),
                  (0, Y[0, i], X[0, i], s[0, i]), (X[k, i], Y[e, i], B - X[k, i], s[e, i])]
    rects += [(0, 0, X[0, 0], Y[0, 0]), (X[k, 0], 0, B - X[k, 0], Y[e, 0]),
              (0, Y[0, k], X[0, e], B - Y[0, k]), (X[k, e], Y[e, k], B - X[k, e], B - Y[e, k])]
    assert len(rects) == 4 * k + 4 and all(min(a, b) >= T and min(a, b) <= 10 * D * T for *_, a, b in rects)
    n = L0 + D * (k * k - 1)
    assert sum(a * b for *_, a, b in rects) <= 32 * D * T * k * n + 256 * D * D * T * T
    tiles(squares + rects, B, B)


cases = [(k, D, k ** 3 + t, k ** 3 + t + l) for k in (1, 3, 5, 7, 9, 11) for D in (1, 2, 5) for t in (0, 1, 40)
         for l in (0, 1, 1000)]
for c in cases:
    block(*c)
print(f"Lemma 8: {len(cases)} grid blocks, k = 1, 3, ..., 11")

# ---- Figures 2 and 12 (left) and the 94 squares, read from the source
src = tex.read_text()
num = r"(-?[0-9.]+)"
fig2 = src[src.index("draw=white,fill=jade!72,line width=.6pt] (0,62)") - 20:]
fig2 = fig2[:fig2.index(r"\end{tikzpicture}")]
sq = [tuple(map(int, m)) for m in re.findall(r"\((\d+),(\d+)\) rectangle \+\+\((\d+),(\d+)\)", fig2)]
assert len(sq) == 21 and len({a for *_, a, b in sq if a == b}) == 21
tiles(sq, 112, 112)
i = src.index("draw=muted,fill=paper,line width=.3pt] (0.000,11.625)") - 20
fig = src[i:src.index(r"\begin{scope}[xshift=76mm]", i)]
R = [tuple(map(Q, m)) for m in re.findall(rf"\({num},{num}\) rectangle \({num},{num}\)", fig)]
lab = [int(m) for m in re.findall(r"\{(\d+)\};", fig)]
unit = Q("0.0775")                                                      # 62 mm for a side of 800
G = [tuple(round(c / unit) for c in r) for r in R]
assert max(abs(a * unit - b) for r, g in zip(R, G) for a, b in zip(g, r)) <= Q("0.0006")
P = [(x, y, a - x, b - y) for x, y, a, b in G]
W = max(x + a for x, _, a, _ in P)
tiles(P, W, W)
assert len(P) == 49 and sorted(lab) == list(range(100, 125)) and [a for _, _, a, b in P[24:] if a == b] == lab
print(f"Figure 2 and Figure 12: exact, boards of side 112 and {W}")

# ---- Theorem 11, the pattern on a face in percent
S = [(4, 22, 20, 20), (22, 76, 20, 20), (40, 40, 20, 20), (58, 4, 20, 20), (76, 58, 20, 20),
     (44, 0, 12, 6), (44, 94, 12, 6), (0, 44, 6, 12), (94, 44, 6, 12)]


def inside(x, y):
    return any(a < x < a + w and b < y < b + h for a, b, w, h in S)


grid = sorted({0, 100} | {c for a, b, w, h in S for c in (a, a + w, b, b + h)})
assert len(grid) - 2 == 14
walls = set()                                                           # unit pieces of cuts between grid lines
cell = list(zip(grid, grid[1:]))
mid = [Q(a + b, 2) for a, b in cell]
for a, b, w, h in S:
    for x in (a, a + w):
        for lo, step in ((grid.index(b), -1), (grid.index(b + h), 1)):
            j = lo if step == 1 else lo - 1
            while 0 <= j < len(cell) and not any(p < x < p + r and q < mid[j] < q + s for p, q, r, s in S):
                walls.add(("v", x, j)); j += step
    for y in (b, b + h):
        for lo, step in ((grid.index(a), -1), (grid.index(a + w), 1)):
            i = lo if step == 1 else lo - 1
            while 0 <= i < len(cell) and not any(q < y < q + s and p < mid[i] < p + r for p, q, r, s in S):
                walls.add(("h", y, i)); i += step
free = {(i, j) for i in range(len(cell)) for j in range(len(cell)) if not inside(mid[i], mid[j])}
count, sides = 0, []
while free:
    todo, comp = [min(free)], set()
    while todo:
        c = todo.pop()
        if c in comp or c not in free:
            continue
        comp.add(c); i, j = c
        if ("v", grid[i + 1] if i + 1 < len(grid) else None, j) not in walls: todo.append((i + 1, j))
        if ("v", grid[i], j) not in walls: todo.append((i - 1, j))
        if ("h", grid[j + 1], i) not in walls: todo.append((i, j + 1))
        if ("h", grid[j], i) not in walls: todo.append((i, j - 1))
    free -= comp
    I, J = {i for i, _ in comp}, {j for _, j in comp}
    assert len(comp) == len(I) * len(J), "a piece is not a rectangle"
    count += 1
    sides += [grid[max(I) + 1] - grid[min(I)], grid[max(J) + 1] - grid[min(J)]]
assert min(sides) >= 2 and max(sides) <= 20 and count <= 225
for k in (0, 1):                                                        # every line across a face meets a tile inside
    spans = sorted((r[k], r[k] + r[k + 2]) for r in S if r[k + 2] != 12)
    reach = 0
    for a, b in spans:
        assert a < reach or a == 0 == reach
        reach = max(reach, b)
    assert reach == 100
assert Q("1.9") > Q(100, 15 * 4) and Q(21) < Q(400, 15) * Q(99, 100)
print(f"Theorem 11: {count} rectangles in a face, sides from {min(sides)} to {max(sides)} percent")

# ---- constants in the proof of Lemma 4
r = Q(4, 3)
assert r ** 13 > 42 and r ** 8 > 9 and Q("3.1") * Q(3, 4) ** 4 < 1
assert Q(11, 42) + Q(1, 20) < 1 / Q("3.1") and 3 / Q("0.275") <= 11
assert r ** 0 and Q(33, 25) > sum(Q("0.275") ** i / f for i, f in enumerate((1, 1, 2, 6, 24, 120))) + Q(1, 1000)  # exp(0.275)
assert 3 * Q("0.33") <= Q("0.99") and 4 * Q("0.25") >= 1 and 1 - Q("0.33") > Q("0.66")
# ---- Theorem 6: W_j, N_j, the lower bound
for j in range(1, 200):
    a, b = 8 ** j * j ** 21, 8 ** (j + 1) * (j + 1) ** 21
    assert 8 * a <= b <= 8 * 2 ** 21 * a
assert Q(5, 3) + 4 + 1 <= 7 and 16 > 4 * 3                              # 4 / sqrt 3 > 2
# ---- Theorem 12: exponents of n and of L
nL, T, N, c = Q(2, 3), Q("0.9"), Q("0.69"), Q("0.3")
assert 1 - 2 * c == Q("0.4") and c + 1 - T == Q("0.4") and Q("0.8") + T / 100 < T * Q("0.97")
assert T * nL == Q("0.6") and N > nL and Q("0.6") * (c + T) > N and Q("0.4") * nL + 2 * N < 2
assert Q("0.6") + 2 * N < 2 and (c + 1) * nL < 1 and 2 - 2 * N + N / 100 < N * Q("0.97")
assert N * Q("0.995") > nL and Q("1.51") * (2 - 2 * N + N / 100) < Q("0.95")
# ---- Theorem 13 and Lemma 21
assert Q("0.92") * (Q(4, 3) + Q("0.95")) > 2 and Q("0.995") > Q("0.92")
for m in (1016, 1036, 5000):
    assert Q(97, 100) * (1001 * m + 1) <= 975 * m and 975 * m + 1 < 996 * (m - 2)
    assert Q(995, 1000) * (1001 * m + 1) <= 1000 * (m - 2) - 1
assert 8 ** 8 > 32 * 5 ** 8
print("Constants of Lemmas 4, 11 and 21 and of Theorems 6, 12 and 13: correct")

# ---- Section 5: the recursion for the number of squares, and the lower bound
F = [0, 1]
while len(F) < 80:
    F.append(F[-1] + F[-2])
Tm = [0, 1, 2]
for m in range(3, 60):
    Tm.append(Tm[-1] + Tm[-2] + 2 + m % 2)
assert all(Tm[m] == F[m + 3] - 2 - (m + 1) % 2 for m in range(1, 60))
assert [Tm[h - 1] + 1 for h in range(3, 11)] == [3, 7, 11, 20, 32, 54, 87, 143]
# ---- Lemma 12: the Fibonacci grid, exact tiling and multiplicities for a = 3


def rect(a, b, x, y, flip, out, i, j, H):
    """tile F_i by F_j, i = j + 3, by squares; append (x, y, side, index)"""
    if j < 3:
        assert F[j] == 1
        out += [(x + t * (not flip), y + t * flip, 1, 1) for t in range(F[i])]
        return
    for t in range(H):
        out.append((x + t * F[j] * (not flip), y + t * F[j] * flip, F[j], j))
    d = H * F[j]
    rect(0, 0, x + d * (not flip), y + d * flip, not flip, out, j, j - 3, H)


for n in range(7, 29, 3):
    H, a, out = 4, 3, []
    p, q = F[n - a], F[n - 2 * a]
    out += [(p * i, p * j, p, n - a) for i, j in product(range(H), repeat=2)] + [(H * p, H * p, q, n - 2 * a)]
    for t in range(H):
        rect(0, 0, t * p, H * p, False, out, n - a, n - 2 * a, H)
        rect(0, 0, H * p, t * p, True, out, n - a, n - 2 * a, H)
    if n <= 19:
        tiles([(x, y, s, s) for x, y, s, _ in out], F[n], F[n])
    else:
        assert sum(s * s for _, _, s, _ in out) == F[n] ** 2
    assert max(sum(1 for o in out if o[3] == i) for i in {o[3] for o in out}) <= 33
print("Theorem 7 and Lemma 12: recursion, Fibonacci grids up to F_28")
print("All checks passed.")
