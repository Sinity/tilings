"""Checks the proof that 1, ..., 18 can stay together (Theorem 2(b) of the paper) and draws its figures.
Exact integers only. Run: python3 -I check18.py [folder for list94.tex, fig18.tex, fig94.tex]"""
import sys
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
start = [tuple(int(n) for n in w.replace("@", ",").split(",")) for w in (here / "start94.txt").read_text().split()]
# The outline, counterclockwise: starting points of the edges A, B, x1, y1, C, x2, u, w, y2, D, x3, y3.
NAMES = "A B x1 y1 C x2 u w y2 D x3 y3".split()
OUTLINE = [(566, 3434), (-5184, 3434), (-5184, -89), (-692, -89), (-692, -404), (-33, -404), (-33, -351), (329, -351),
           (329, -156), (1585, -156), (1585, 1591), (566, 1591)]
ROUND = "A B C D y1 x3 u w".split()
PAYS = {"y1": "x1", "x3": "y3", "u": "x2", "w": "y2"}  # the edge across the corner must be longer

def lengths(P):
    return {k: abs(P[i][0] - P[i - 11][0]) + abs(P[i][1] - P[i - 11][1]) for i, k in enumerate(NAMES)}

def disjoint(q, r):
    (s, x, y), (t, a, b) = q, r
    return x + s <= a or a + t <= x or y + s <= b or b + t <= y

def inside(q, P):
    """No edge of the outline enters the square, and its centre is inside (a ray to the right, coordinates times 4)."""
    s, x, y = q
    odd = 0
    for i in range(12):
        (a, b), (c, d) = P[i], P[i - 11]
        if max(a, c) > x and min(a, c) < x + s and max(b, d) > y and min(b, d) < y + s:
            return False
        odd += a == c and 2 * a > 2 * x + s and 4 * min(b, d) < 4 * y + 2 * s + 1 < 4 * max(b, d)
    return odd % 2 == 1

# 1. The 94 squares: different, disjoint, and they fill the outline; 1, ..., 18 stay together along segments.
assert len(start) == 94 == len({s for s, _, _ in start})
assert all(disjoint(q, r) for q, r in combinations(start, 2)) and all(inside(q, OUTLINE) for q in start)
twice = sum(OUTLINE[i][0] * OUTLINE[i - 11][1] - OUTLINE[i - 11][0] * OUTLINE[i][1] for i in range(12))
assert twice == 2 * sum(s * s for s, _, _ in start)
at = {s: (x, y) for s, x, y in start}
def segment(s, t):
    (x, y), (a, b) = at[s], at[t]
    dx, dy = min(x + s, a + t) - max(x, a), min(y + s, b + t) - max(y, b)
    return min(dx, dy) == 0 < max(dx, dy)
assert all(any(segment(s, t) for t in range(1, s)) for s in range(2, 19))
e0 = lengths(OUTLINE)
assert list(e0.values()) == [5750, 3523, 4492, 315, 659, 53, 362, 195, 1256, 1747, 1019, 1843]

# 2. The four sequences. Index 0 of each list is the term with number -1.
def sequence(a, b, n=90):
    z = [a, b]
    while len(z) < n:
        z.append(z[-1] + z[-2])
    return z
p, q, r, s = (sequence(e0[a], e0[b]) for a, b in (("y1", "C"), ("x3", "D"), ("B", "A"), ("w", "u")))
for i in 0, 1:  # hence for all later numbers, by addition
    assert r[i] > p[i + 1] and r[i] > q[i + 1] and p[i] > s[i] and q[i] > s[i + 1]
for k in 19, 20:  # hence for all k >= 19
    assert p[k + 1] < q[k - 1] < r[k - 3] < s[k + 3] < p[k + 2]
terms = [x for z in (p, q, r, s) for x in z[1:70]]
assert len(set(terms)) == len(terms) and not set(terms) & set(at)

# 3. Twelve rounds with coordinates: a square on an edge moves this edge outwards by its own length.
P, tiles = list(OUTLINE), list(start)
def closed_form(j):
    P1, Q1, R1, S1, P2, Q2, R2, S2 = (z[i] for i in (2 * j, 2 * j + 1) for z in (p, q, r, s))  # numbers 2j-1 and 2j
    return {"A": R2, "B": R1, "x1": R2 - P2 - 599, "y1": P1, "C": P2, "x2": P1 - S1 - 67, "u": S2, "w": S1,
            "y2": Q1 - S2 + 599, "D": Q2, "x3": Q1, "y3": R1 - Q2 + 67}
assert closed_form(0) == e0
for j in range(12):
    for k in ROUND:
        e, i = lengths(P), NAMES.index(k)
        assert k not in PAYS or e[k] < e[PAYS[k]]
        (a, b), (c, d), n = P[i], P[i - 11], e[k]
        ox, oy = (d - b) // n, (a - c) // n  # outward normal
        new = (n, min(a, c, a + n * ox), min(b, d, b + n * oy))
        assert all(disjoint(new, t) for t in tiles)
        tiles.append(new)
        P[i], P[i - 11] = (a + n * ox, b + n * oy), (c + n * ox, d + n * oy)
    assert lengths(P) == closed_form(j + 1)
assert len({t[0] for t in tiles}) == len(tiles) == 94 + 8 * 12

# 4. The 17 rectangles. From round 3 on every side lies between N/4 and 4N for N = x2, with a margin of 2 for rounding.
# Every quantity is F + c with F(j) = term number 2j of a sequence z_k = z_(k-1) + z_(k-2) and a constant c. If F is larger
# than -c at two consecutive numbers >= 0, then F grows from there on and the inequality holds for ever.
def form(name):
    """closed_form as (coefficients of the terms 2j-1 and 2j of p, q, r, s; constant)"""
    c = {"x1": -599, "x2": -67, "y2": 599, "y3": 67}.get(name, 0)
    v = {"A": "r0", "B": "r1", "x1": "r0-p0", "y1": "p1", "C": "p0", "x2": "p1-s1", "u": "s0", "w": "s1", "y2": "q1-s0",
         "D": "q0", "x3": "q1", "y3": "r1-q0"}[name].split("-")
    return [(1 - 2 * i, {"p": p, "q": q, "r": r, "s": s}[t[0]], int(t[1])) for i, t in enumerate(v)], c
def positive_from(parts, constant, j0):
    """sum of coefficient * form(name) + constant > 0 for all j >= j0"""
    value = lambda k: sum(m * g * z[k + 1 - back] for m, name in parts for g, z, back in form(name)[0])
    c = constant + sum(m * form(name)[1] for m, name in parts)
    return all(value(k) > max(0, -c) for k in (2 * j0, 2 * j0 + 1))
CUTS = [("x1", 8), ("y1", 1), ("x3", 2), ("y3", 3), ("u", 1), ("x2", 1), ("y2", 2), ("x2 w", 1)]
for edges, parts in CUTS:  # each part has length L/parts, up to rounding by less than 1
    L = [(1, k) for k in edges.split()]
    assert positive_from([(4 * m, k) for m, k in L] + [(-parts, "x2")], -8 * parts, 3), edges
    assert positive_from([(4 * parts, "x2")] + [(-m, k) for m, k in L], -2 * parts, 3), edges
assert 8 * 1 + 2 * 3 + 1 * 1 + 2 * 1 == 17
print("94 squares, 12 rounds, all inequalities, 17 rectangles: correct")

# 5. Figures.
if len(sys.argv) > 1:
    out = Path(sys.argv[1])
    num = lambda n: f"$-${-n}" if n < 0 else str(n)
    (out / "list94.tex").write_text(";\n".join(rf"\mbox{{{s}\,@\,{num(x)},{num(y)}}}" for s, x, y in sorted(start)) + ".\n")
    def squares(unit, seen, small, top):
        lines = [rf"\begin{{tikzpicture}}[x={unit}mm,y={unit}mm,line join=round]"]
        for s, x, y in seen:
            mm = s * unit
            lines.append(rf"\filldraw[fill=jade!{80 if s <= 18 else 14},draw=white,line width={min(.8, .1 + mm / 12):.2f}pt] ({x},{y}) rectangle ++({s},{s});")
            if mm > small:
                size = min(top, mm * 1.05)
                lines.append(rf"\node[text={'white' if s <= 18 else 'ink'},font=\sffamily\fontsize{{{size:.1f}}}{{{size:.1f}}}\selectfont,inner sep=0pt] at ({x + s / 2},{y + s / 2}) {{{s}}};")
        return lines
    f = squares(.92, [t for t in sorted(start) if t[0] <= 18], 1, 11)
    (out / "fig18.tex").write_text("\n".join(f + [r"\end{tikzpicture}"]) + "\n")
    f = squares(.0195, sorted(start, reverse=True), 4.5, 12)
    x0, x1 = min(a for a, _ in OUTLINE), max(a for a, _ in OUTLINE)
    y0, y1 = min(b for _, b in OUTLINE), max(b for _, b in OUTLINE)
    dash = r"\draw[clay,densely dashed,line width=.7pt] "
    f.append(r"\draw[clay,line width=.7pt] (-130,-140) rectangle (120,110);")
    f += [dash + f"({x0},-89)--({x0},{y0})--(-692,{y0});", dash + f"(-33,{y0})--({x1},{y0})--({x1},-156);",
          dash + f"({x1},1591)--({x1},{y1})--(566,{y1});", r"\end{tikzpicture}"]
    (out / "fig94.tex").write_text("\n".join(f) + "\n")
