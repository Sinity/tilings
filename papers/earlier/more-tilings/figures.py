"""Draws Figure 3 of more-tilings.tex. The grid block on the left is checked in exact arithmetic,
the plan on the right is a sketch. Run: python3 -I figures.py"""
from pathlib import Path
from itertools import combinations

def grid_block(k, L0, margin):
    """The squares (s, x, y) with sides L0, ..., L0 + k^2 - 1, the pieces of the margin, the board side."""
    r = lambda u, v: (k - 1 - u) * k + v if (u + v) % 2 == 0 else (k - 1 - v) * k + (k - 1 - u)
    s = [[L0 + r(u, v) for v in range(k)] for u in range(k)]
    side = k * L0 + 2 * margin
    X = [[margin] + [0] * (k - 1)]                      # X[u][v]: cut u of row v
    for u in range(k): X.append([X[0][0] + sum(s[t][0] for t in range(u + 1))] + [0] * (k - 1))
    for v in range(k - 1):                              # shift row v + 1 so that cut u agrees, u + v odd
        u0 = 1 - v % 2
        X[0][v + 1] = X[u0][v] - sum(s[t][v + 1] for t in range(u0))
        for u in range(k): X[u + 1][v + 1] = X[u][v + 1] + s[u][v + 1]
        assert all(X[u][v] == X[u][v + 1] for u in range(1, k) if (u + v) % 2 == 1)
    Y = [[margin] for _ in range(k)]                    # Y[u][v]: cut v of column u
    for v in range(k): Y[0].append(Y[0][v] + s[0][v])
    for u in range(k - 1):                              # Y agrees for u + v even
        v0 = u % 2
        Y[u + 1] = [Y[u][v0] - sum(s[u + 1][t] for t in range(v0))]
        for v in range(k): Y[u + 1].append(Y[u + 1][v] + s[u + 1][v])
        assert all(Y[u][v] == Y[u + 1][v] for v in range(1, k) if (u + v) % 2 == 0)
    squares = [(s[u][v], X[u][v], Y[u][v]) for u in range(k) for v in range(k)]
    # margin: prolong the outer sides of the boundary squares straight to the wall
    rest = []
    for v in range(k):
        for x0, x1, u in ((0, X[0][v], 0), (X[k][v], side, k - 1)):
            rest.append((x0, Y[u][v], x1, Y[u][v + 1]))
    for u in range(k):
        for y0, y1, v in ((0, Y[u][0], 0), (Y[u][k], side, k - 1)):
            rest.append((X[u][v], y0, X[u + 1][v], y1))
    rest += [(0, 0, X[0][0], Y[0][0]), (X[k][0], 0, side, Y[k - 1][0]),
             (0, Y[0][k], X[0][k - 1], side), (X[k][k - 1], Y[k - 1][k], side, side)]
    pieces = [(x, y, x + n, y + n) for n, x, y in squares] + rest
    assert sorted(n for n, _, _ in squares) == list(range(L0, L0 + k * k)) and len(rest) == 4 * k + 4
    assert all(0 <= a < c <= side and 0 <= b < d <= side for a, b, c, d in pieces)
    assert sum((c - a) * (d - b) for a, b, c, d in pieces) == side ** 2
    for (a, b, c, d), (p, q, r_, t) in combinations(pieces, 2):
        assert c <= p or r_ <= a or d <= q or t <= b
    return squares, rest, side

squares, rest, side = grid_block(5, 100, 150)
print("board", side, "sides", min(squares)[0], "to", max(squares)[0])
f = 62 / side
out = [r"\begin{tikzpicture}[x=1mm,y=1mm,font=\sffamily\small,line join=round]"]
box = lambda a, b, c, d, style: rf"\filldraw[{style}] ({a:.3f},{b:.3f}) rectangle ({c:.3f},{d:.3f});"
for a, b, c, d in rest: out.append(box(a * f, b * f, c * f, d * f, "draw=muted,fill=paper,line width=.3pt"))
for n, x, y in squares:
    out.append(box(x * f, y * f, (x + n) * f, (y + n) * f, "draw=white,fill=jade!48,line width=.6pt"))
    out.append(rf"\node[font=\sffamily\bfseries\fontsize{{8}}{{8}}\selectfont,text=ink,inner sep=0pt] at ({(x + n / 2) * f:.3f},{(y + n / 2) * f:.3f}) {{{n}}};")
# right: shelves on a grid of N = 2, square of side L = 61, L' = 58
out.append(r"\begin{scope}[xshift=76mm]")
G, L, L1 = 2, 61, 58
out.append(box(0, 0, L, L, "draw=none,fill=paper"))
out.append(rf"\draw[thinrule,line width=.25pt,step={G}] (0,0) grid ({L1},{L1});")
out.append(rf"\draw[thinrule,line width=.25pt] ({L1},0) grid[xstep={L - L1},ystep={G}] ({L1},{L1});")
for t in range(0, L1 + 1, G):
    out.append(rf"\draw[thinrule,line width=.25pt] ({L1},{t})--({L},{t}) ({t},{L1})--({t},{L});")
sizes = [18, 16, 14, 10, 10, 10, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6] + [2] * 34
x = y = 0; shelf = sizes[0]
for c in sizes:
    if x + c > L1: x, y, shelf = 0, y + shelf, c
    assert y + c <= L1
    if c > G:
        b = c - 1.35 * G
        out.append(box(x, y, x + c, y + c, "draw=ink,fill=white,line width=.4pt"))
        out.append(box(x + .2, y + .2, x + b, y + b, "draw=none,fill=jade!48"))
    else:
        out.append(box(x, y, x + c, y + c, "draw=ink,fill=white,line width=.3pt"))
        out.append(box(x + .65, y + .65, x + 1.35, y + 1.35, "draw=none,fill=clay"))
    x += c
out += [rf"\draw[ink,line width=.8pt] (0,0) rectangle ({L},{L});", r"\end{scope}", r"\end{tikzpicture}"]
Path(__file__).with_name("fig-blocks.tex").write_text("\n".join(out) + "\n")
