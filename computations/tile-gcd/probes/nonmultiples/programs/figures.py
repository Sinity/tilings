"""Skeletons of the two squares in results/ (exact integers), and TikZ figures.
usage: figures.py OUTDIR   writes fig-skeletons.tex, fig-squares.tex and results/skeletons.txt
The skeleton is recovered from the square: the heights of the vertices of the candidate graph are found from the placed nonmultiples."""
import sys
from math import gcd
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from check import parse
from verify_board import check_board

def read(name):
    L = open(f'results/{name}.txt').read().split('\n')
    cand = next(l for l in L if l.startswith('# candidate:')).split(':', 1)[1]
    rows = [tuple(map(int, l.split())) for l in L if l.strip() and l[0] != '#']
    return cand, rows[0][0], rows[1:]

def skeleton(name, m):
    cand, side, tiles = read(name)
    t, k, e, y, adj, E, face, nf = parse(cand)
    S = [q for q in tiles if q[2] % m]
    g = gcd(side, *[c for q in S for c in q]); side //= g; S = [tuple(c // g for c in q) for q in S]
    zero = [i for i, (u, v) in enumerate(E) if i != e and (y[u] - y[v]) % m == 0]
    edges = [i for i in range(len(E)) if i != e and i not in zero]
    assert len(S) == len(edges) == k
    for a, b in (E[e], E[e][::-1]):
        for mirror in (1, -1):
            r = place(E, face, edges, S, {a: 0, b: side}, e, side, mirror)
            if r:
                h, x = r
                R = []
                for i in zero:
                    u, v = E[i]; p, q = x[face[u, v]], x[face[v, u]]
                    R.append((min(p, q), min(h[u], h[v]), abs(p - q), abs(h[u] - h[v])))
                assert all(w % m == 0 and z % m == 0 and w and z for *_, w, z in R)
                B = R + [(a, b, s, s) for a, b, s in S]
                check_board(side, side, B)
                return side, S, R, g
    raise SystemExit('no skeleton found')

def place(E, face, edges, S, h, e, side, mirror):
    u, v = E[e]; x = {}
    s, t = (u, v) if h[u] == 0 else (v, u)
    l, r = face[s, t], face[t, s]                 # the board lies between its two outer faces
    x[l], x[r] = (0, side) if mirror == 1 else (side, 0)
    def rec(left, free, h, x):
        if not left: return (h, x) if len(h) == max(max(q) for q in E) + 1 else None
        i = next((i for i in left if E[i][0] in h or E[i][1] in h), None)
        if i is None: return None
        u, v = E[i]
        for q in free:
            X, Y, s = q
            for lo, hi in ((u, v), (v, u)):
                if h.get(lo, Y) != Y or h.get(hi, Y + s) != Y + s: continue
                p, r = face[lo, hi], face[hi, lo]
                a, b = (X + s, X) if mirror == 1 else (X, X + s)   # opposite sense to the board
                if x.get(p, a) != a or x.get(r, b) != b: continue
                z = rec([j for j in left if j != i], [o for o in free if o != q], {**h, lo: Y, hi: Y + s}, {**x, p: a, r: b})
                if z: return z
        return None
    return rec(edges, S, h, x)

def box(x, y, w, h, fill, line): return f'\\filldraw[draw=white,fill={fill},line width={line}pt] ({x},{y}) rectangle ++({w},{h});'

def picture(side, mm, items, labels, line):
    out = [f'\\begin{{tikzpicture}}[x={mm / side:.7f}mm,y={mm / side:.7f}mm]'] + [box(*i, line) for i in items]
    for x, y, w, h, text, col in labels:
        size = min(h * mm / side / 2.2, w * mm / side / (0.95 * len(text.replace('$\\times$', 'x'))))
        if size < 0.9: continue
        fs = 'footnotesize' if size > 2.0 else 'scriptsize' if size > 1.55 else 'tiny'
        out.append(f'\\node[inner sep=0pt,font=\\sffamily\\{fs},text={col}] at ({x + w / 2},{y + h / 2}) {{{text}}};')
    return '\n'.join(out + [f'\\draw[ink,line width=0.7pt] (0,0) rectangle ({side},{side});', '\\end{tikzpicture}'])

def main():
    out = sys.argv[1]; sk = []; sq = []; txt = []
    for name, m in (('p5-twelve', 5), ('m4-eleven', 4)):
        side, S, R, g = skeleton(name, m)
        txt += [f'{name}: m = {m}, side {side}, the square has side {side * g} = {side} * {g}',
                'squares x y s: ' + '; '.join('%d %d %d' % q for q in sorted(S, key=lambda q: q[2])),
                'rectangles x y w h: ' + '; '.join('%d %d %d %d' % q for q in sorted(R))]
        items = [(*r, 'sea') for r in R] + [(x, y, s, s, 'jade') for x, y, s in S]
        labels = [(*r, f'{r[2]}$\\times${r[3]}', 'muted') for r in R] + [(x, y, s, s, str(s), 'white') for x, y, s in S]
        sk.append(picture(side, 74, items, labels, 0.6))
        _, full, tiles = read(name)
        sq.append(picture(full, 74, [(x, y, s, s, 'jade' if s % m else 'sea') for x, y, s in tiles], [], 0.3))
    open(out + '/fig-skeletons.tex', 'w').write('\\hfill%\n'.join(s + '%\n' for s in sk))
    open(out + '/fig-squares.tex', 'w').write('\\hfill%\n'.join(s + '%\n' for s in sq))
    open('results/skeletons.txt', 'w').write('\n'.join(txt) + '\n'); print('\n'.join(txt))
main()
