"""Generate the figures (TikZ for the paper, SVG for the README).

Exact integer data only; the dissections are the ones checked in
TileGcd/Witness.lean and TileGcd/Sharp.lean.
Run: python3 paper/figures.py OUTPUT_DIR
It writes fig-*.tex and a plain witnesses.svg. The witnesses.svg in this folder shows the
same figure with the text converted to outlines.
"""
import sys
from pathlib import Path

def table(width, sides):
    heights = [0] * width
    for s in sides:
        y = min(heights); x = heights.index(y)
        assert heights[x:x + s] == [y] * s
        heights[x:x + s] = [y + s] * s
        yield x, y, s

BOUWKAMP = (259, 261, 2, [(0, 0, 131), (130, 131, 1), (130, 132, 129), (0, 131, 130),
    (131, 0, 72), (131, 72, 60), (191, 72, 28), (191, 100, 32), (203, 0, 56),
    (203, 56, 16), (219, 56, 40), (219, 96, 4), (223, 96, 36)])
S110 = (110, 110, 2, list(table(110, [60, 50, 23, 27, 24, 22, 14, 7, 16, 8, 6, 12, 15, 13,
    2, 28, 26, 4, 21, 3, 18, 17])))
S316 = (316, 316, 3, list(table(316, [172, 144, 65, 79, 78, 57, 37, 36, 52, 14, 93, 33, 24,
    23, 13, 66, 12, 9, 15, 10, 3, 55, 54, 48])))
R195 = (195, 141, 3, list(table(195, [71, 72, 52, 19, 33, 70, 1, 5, 14, 69, 4, 9, 56])))

def check(w, h, m, tiles):
    assert len({s for _, _, s in tiles}) == len(tiles)
    cells = set()
    for x, y, s in tiles:
        assert 0 <= x and x + s <= w and 0 <= y and y + s <= h
        for a in range(x, x + s):
            for b in range(y, y + s):
                assert (a, b) not in cells
                cells.add((a, b))
    assert len(cells) == w * h

def body(w, h, m, tiles, u, minlabel):
    out = []
    for x, y, s in sorted(tiles, key=lambda t: t[2] % m != 0):
        fill = "jade" if s % m else "paper"
        out.append(f"\\filldraw[draw=white,fill={fill},line width=0.6pt] ({x},{y}) rectangle ++({s},{s});")
        if s * u >= minlabel:
            col = "white" if s % m else "muted"
            fs = "\\bfseries\\footnotesize" if s * u >= 9 else "\\bfseries\\scriptsize" if s * u >= 5 else "\\bfseries\\tiny"
            out.append(f"\\node[inner sep=0pt,font=\\sffamily{fs},text={col}] at ({x + s / 2},{y + s / 2}) {{{s}}};")
    out.append(f"\\draw[ink,line width=0.7pt] (0,0) rectangle ({w},{h});")
    return out

def tikz(board, size_mm, minlabel=2.6):
    w, h, m, tiles = board
    u = size_mm / max(w, h)
    return "\n".join([f"\\begin{{tikzpicture}}[x={u:.5f}mm,y={u:.5f}mm]"]
                     + body(w, h, m, tiles, u, minlabel) + ["\\end{tikzpicture}"])

CLASS = {0: "jade", 1: "lacquer", 2: "plum"}
STYLE = {0: "solid", 1: "dash pattern=on 5pt off 2pt", 2: "dash pattern=on 1.2pt off 1.8pt"}

def levels(board, size_mm):
    """The board, its level graph drawn as a ladder, and the signed sums."""
    w, h, m, tiles = board
    u = size_mm / w
    big = [t for t in tiles if t[2] % m]
    hs = sorted({v for _, y, s in big for v in (y, y + s)})
    top = h * u
    pos = {v: top * k / (len(hs) - 1) for k, v in enumerate(hs)}
    out = ["\\begin{tikzpicture}[x=1mm,y=1mm]", f"\\begin{{scope}}[x={u:.5f}mm,y={u:.5f}mm]"]
    out += body(w, h, m, tiles, u, 2.6) + ["\\end{scope}"]
    x0, x1 = size_mm + 9, size_mm + 55
    out.append(f"\\node[anchor=south east,font=\\sffamily\\scriptsize,text=muted] at ({x0 - .3:.2f},{top + 2:.2f}) {{height}};")
    out.append(f"\\node[anchor=south west,font=\\sffamily\\scriptsize,text=muted] at ({x1 + 1:.2f},{top + 2:.2f}) {{signed sum at this height}};")
    for v in hs:
        c, y = CLASS[v % m], pos[v]
        out.append(f"\\draw[{c},line width=.35pt] ({size_mm + .4:.2f},{v * u:.3f}) -- ({x0 - 6.5:.2f},{y:.3f});")
        out.append(f"\\draw[{c},{STYLE[v % m]},line width=1pt] ({x0:.2f},{y:.3f}) -- ({x1:.2f},{y:.3f});")
        out.append(f"\\node[fill=white,inner sep=1pt,anchor=east,font=\\sffamily\\scriptsize,text={c}] at ({x0 - .3:.2f},{y:.3f}) {{{v}}};")
        ups = sorted((s for _, y_, s in big if y_ + s == v), reverse=True)
        dns = sorted((s for _, y_, s in big if y_ == v), reverse=True)
        tot = sum(ups) - sum(dns)
        assert tot % m == 0
        expr = "+".join(map(str, ups)) + "".join(f"-{s}" for s in dns)
        out.append(f"\\node[anchor=west,font=\\scriptsize,text={c}] at ({x1 + 1:.2f},{y:.3f}) {{${expr}={tot}$}};")
    order = sorted(big, key=lambda t: (t[1], t[0]))
    for k, (_, y, s) in enumerate(order):
        x = x0 + (x1 - x0) * (k + .5) / len(order)
        a, b = pos[y], pos[y + s]
        out.append(f"\\draw[ink,line width=.8pt] ({x:.2f},{a:.3f}) -- ({x:.2f},{b:.3f});")
        out.append(f"\\fill[ink] ({x:.2f},{a:.3f}) circle (.55) ({x:.2f},{b:.3f}) circle (.55);")
        ks = [hs.index(y), hs.index(y + s)]
        # label in the middle of the lowest gap the edge crosses
        ly = (pos[hs[ks[0]]] + pos[hs[ks[0] + 1]]) / 2
        out.append(f"\\node[fill=white,inner sep=.8pt,font=\\sffamily\\scriptsize,text=ink] at ({x:.2f},{ly:.3f}) {{{s}}};")
    for r in range(m):
        assert sum((y + s) % m == r and s or 0 for _, y, s in big) == sum(y % m == r and s or 0 for _, y, s in big)
    return "\n".join(out + ["\\end{tikzpicture}"])

def svg(panels, path, side=420, gap=44, pad=20):
    width = side * len(panels) + gap * (len(panels) - 1) + 2 * pad
    height = side + 2 * pad
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
             f'viewBox="0 0 {width} {height}" font-family="Source Sans Pro, Helvetica, Arial, sans-serif">',
             '<rect width="100%" height="100%" fill="#ffffff"/>']
    ox = pad
    for w, h, m, tiles in panels:
        k = side / max(w, h)
        top = pad + side - h * k
        for x, y, s in tiles:
            px, py, a = ox + x * k, top + (h - y - s) * k, s * k
            fill = "#006F68" if s % m else "#F0F5F5"
            parts.append(f'<rect x="{px:.1f}" y="{py:.1f}" width="{a:.1f}" height="{a:.1f}" '
                         f'fill="{fill}" stroke="#ffffff" stroke-width="1.2"/>')
            if a >= 11:
                col = "#ffffff" if s % m else "#4B626B"
                fs = 15 if a >= 34 else 10 if a >= 16 else 8
                parts.append(f'<text x="{px + a/2:.1f}" y="{py + a/2 + fs*0.35:.1f}" '
                             f'font-size="{fs}" font-weight="600" text-anchor="middle" fill="{col}">{s}</text>')
        parts.append(f'<rect x="{ox}" y="{top:.1f}" width="{w*k:.1f}" height="{h*k:.1f}" '
                     f'fill="none" stroke="#152B38" stroke-width="1.4"/>')
        ox += side + gap
    parts.append("</svg>")
    Path(path).write_text("\n".join(parts) + "\n")

if __name__ == "__main__":
    for b, k in ((BOUWKAMP, 3), (S110, 8), (S316, 10), (R195, 9)):
        check(*b)
        assert sum(s % b[2] != 0 for *_, s in b[3]) == k
    if len(sys.argv) > 1:  # TikZ snippets, inlined into tile-gcd.tex
        out = Path(sys.argv[1])
        for name, text in (("bouwkamp", tikz(BOUWKAMP, 44)), ("s110", tikz(S110, 54)),
                           ("s316", tikz(S316, 54)), ("levels", levels(R195, 58))):
            (out / f"fig-{name}.tex").write_text(text + "\n")
        svg([S110, S316], out / "witnesses.svg")
    print("ok")
