"""Checks Figures 1 and 3 and the rectangle in Figure 5 of triangles.tex in exact arithmetic and draws Figures 1 to 5.
Run: python3 -I figures.py [FOLDER]   (with FOLDER it writes the pictures there as fig-*.tex)"""
import sys
from pathlib import Path
from itertools import combinations

def squared_square(side, code):
    """Squares (s, x, y) of a Bouwkamp code, laid row by row at the lowest free place."""
    sky, out = [[0, side, 0]], []
    for row in code.strip("()").split(")("):
        row = [int(a) for a in row.split(",")]
        k = min(range(len(sky)), key=lambda k: sky[k][2])
        x, width, height = sky[k]
        assert sum(row) == width
        new = []
        for s in row:
            out.append((s, x, height)); new.append([x, s, height + s]); x += s
        sky[k:k + 1] = new
        merged = []
        for part in sky:
            if merged and merged[-1][2] == part[2]: merged[-1][1] += part[1]
            else: merged.append(part)
        sky = merged
    assert sky == [[0, side, side]]
    check(out, side, side)
    return out

def check(squares, width, height):
    assert len({s for s, _, _ in squares}) == len(squares)
    assert sum(s * s for s, _, _ in squares) == width * height
    assert all(0 <= x <= width - s and 0 <= y <= height - s for s, x, y in squares)
    for (s, x, y), (t, u, v) in combinations(squares, 2):
        assert x + s <= u or u + t <= x or y + s <= v or v + t <= y

A = squared_square(112, "(50,35,27)(8,19)(15,17,11)(6,24)(29,25,9,2)(7,18)(16)(42)(4,37)(33)")
B = squared_square(110, "(60,50)(23,27)(24,22,14)(7,16)(8,6)(12,15)(13)(2,28)(26)(4,21,3)(18)(17)")
A = [(s, x, 112 - y - s) for s, x, y in A]

R = 3 ** .5 / 2
def pt(i, j): return f"({i + j / 2:.3f},{j * R:.3f})"
def poly(points, style): return rf"\filldraw[{style}] " + "--".join(pt(*p) for p in points) + "--cycle;"
def up(i, j, n): return [(i, j), (i + n, j), (i, j + n)]
def down(i, j, n): return [(i, j), (i - n, j), (i, j - n)]        # (i, j) is the upper right corner
def label(points, text, size, colour="ink"):
    i, j = (sum(p[k] for p in points) / len(points) for k in (0, 1))
    return rf"\node[text={colour},font=\sffamily\bfseries\fontsize{{{size:.1f}}}{{{size:.1f}}}\selectfont,inner sep=0pt] at {pt(i, j)} {{{text}}};"
def write(name, lines, unit):
    head = rf"\begin{{tikzpicture}}[x={unit}mm,y={unit}mm,line join=round]"
    if sys.argv[1:]: Path(sys.argv[1], name).write_text("\n".join([head, *lines, r"\end{tikzpicture}"]) + "\n")

UP, DOWN = "draw=white,fill=jade!58,line width=.35pt", "draw=white,fill=jade!20,line width=.35pt"
ONCE, OLD = "draw=white,fill=clay!55,line width=.6pt", "draw=white,fill=ink!16,line width=.6pt"

# Figure 1: a squared square, sheared and cut
unit, out = .42, []
for s, x, y in A:
    out.append(rf"\filldraw[draw=white,fill=jade!38,line width=.5pt] ({x},{y}) rectangle ++({s},{s});")
    if s > 14: out.append(rf"\node[font=\sffamily\bfseries\fontsize{{{min(9, s * .3):.1f}}}{{9}}\selectfont,text=ink,inner sep=0pt] at ({x + s / 2},{y + s / 2}) {{{s}}};")
out.append(r"\draw[ink,line width=.8pt,-{Stealth[length=2.4mm]}] (122,56)--(142,56);")
out.append(r"\begin{scope}[xshift=64mm]")
for s, x, y in A:
    for t, style in ((up(x, y, s), UP), (down(x + s, y + s, s), DOWN)):
        out.append(poly(t, style))
        if s > 23: out.append(label(t, s, min(9, s * .2)))
out.append(r"\end{scope}")
write("fig-shear.tex", out, unit)

# Figure 3: one step, exact for L = 6160
L = 6160
squares = [(55 * s, 55 * x, 55 * y) for s, x, y in A] + [(56 * s, 56 * x + L, 56 * y) for s, x, y in B]
check(squares, 2 * L, L)
assert not {s for s, _, _ in squares} & {L, 2 * L}
small = L / 6160 * .006                       # millimetres per unit
out = [poly(up(2 * L * small, 0, L * small), OLD), poly(up(0, 0, 2 * L * small), ONCE)]
area = L * L + (2 * L) ** 2
for n, X, Y in squares:
    i, j = X, 2 * L + Y - X                   # the parallelogram: i = X, i + j = 2 L + Y
    for t, style in ((up(i, j, n), UP), (down(i + n, j, n), DOWN)):
        for a, b in t: assert 0 <= a <= 2 * L <= a + b <= 3 * L
        area += n * n
        out.append(poly([(a * small, b * small) for a, b in t], style))
assert area == (3 * L) ** 2
out.append(label([(p[0] * small, p[1] * small) for p in up(2 * L, 0, L)], "$L$", 13))
out.append(label([(p[0] * small, p[1] * small) for p in up(0, 0, 2 * L)], "$2L$", 16))
write("fig-step.tex", out, 1)
print("Figure 3:", len(squares), "different squares, sides", min(squares)[0], "to", max(squares)[0])

# Figure 4: three steps. A triangle is i >= a, j >= b, k >= c with k = -(i + j).
def tri(a, b, c): n = -(a + b + c); return up(a, b, n)
c3, out, n = [0, 0, -1], [], 1
pieces = [(tri(*c3), OLD, None)]
for d in range(3):
    new = list(c3); new[d] -= 2 * n; new[(d + 2) % 3] += n
    once = tri(*new)
    # the two rhombi: X from 0 to 2 n along coordinate d, Y from 0 to n against coordinate d + 2
    def corner(X, Y):
        q = [0, 0, 0]; q[d] = c3[d] - 2 * n + X; q[(d + 2) % 3] = c3[(d + 2) % 3] + n - Y
        q[(d + 1) % 3] = -q[d] - q[(d + 2) % 3]
        return q[0], q[1]
    for X in (0, n):
        pieces.append(([corner(X, 0), corner(X + n, 0), corner(X + n, n), corner(X, n)],
                       "draw=white,fill=jade!28,line width=.6pt", None))
    pieces.append((once, ONCE, 2 * n))
    c3[d] -= 2 * n; n *= 3
assert n == 27 and c3 == [-2, -6, -19]
area2 = lambda P: abs(sum(P[k][0] * P[(k + 1) % len(P)][1] - P[(k + 1) % len(P)][0] * P[k][1] for k in range(len(P))))
assert sum(area2(P) for P, _, _ in pieces) == 27 ** 2
for P, style, name in pieces:
    out.append(poly(P, style))
    if name: out.append(label(P, f"${name}L$", {2: 6.5, 6: 11, 18: 16}[name]))
write("fig-growth.tex", out, 3.6)

# Figure 2: three sectors around one triangle
out, r = [r"\clip (-15,-12) rectangle (25,20);"], 80
m = 9
for P, colour in (([(m, 0), (m + r, 0), (m + r, r), (-r, m + r), (0, m)], "jade!34"),
                  ([(0, m), (-r, m + r), (-r, 0), (0, -r), (0, 0)], "clay!30"),
                  ([(0, 0), (0, -r), (r, -r), (m + r, 0), (m, 0)], "ink!16")):
    out.append(poly(P, f"draw=white,fill={colour},line width=1.4pt"))
out += [poly(up(0, 0, m), "draw=white,fill=jade,line width=1.4pt"), label(up(0, 0, m), "$m$", 13, "white")]
write("fig-sectors.tex", out, 1.5)

# Figure 5: the 32 x 33 rectangle of nine squares, sheared and cut, completes a rhombus of side 65
nine = [(18, 0, 0), (15, 0, 18), (14, 18, 0), (10, 22, 14), (9, 23, 24), (8, 15, 25), (7, 15, 18), (4, 18, 14), (1, 22, 24)]
check(nine, 32, 33)
assert 2 * 32 * 33 + 32 ** 2 + 33 ** 2 + 65 ** 2 == 2 * 65 ** 2
out = [poly(up(32, 0, 33), ONCE), poly(up(0, 33, 32), ONCE), poly(down(65, 65, 65), ONCE)]
out += [label(up(32, 0, 33), 33, 12), label(up(0, 33, 32), 32, 12), label(down(65, 65, 65), 65, 14)]
for s, x, y in nine:
    for t, style in ((up(x, y, s), UP), (down(x + s, y + s, s), DOWN)):
        out.append(poly(t, style))
        if s > 1: out.append(label(t, s, min(10, 1 + s * .6)))
write("fig-rhombus.tex", out, 1.3)
