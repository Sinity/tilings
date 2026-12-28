#!/usr/bin/env python3
"""Tests of the finite constructions in "Odd squares among the even ones".

Only the standard library, exact arithmetic, fixed seeds. Each function names the section it tests.
A partition test compares, on every elementary cell of a window, the number of pieces that cover it with 1.
"""
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import combinations
from random import Random

INF = 10 ** 15


def square(x, y, s):
    return (x, y, x + s, y + s)


def partition(pieces, window):
    """The rectangles (x0, y0, x1, y1), cut off at the window, cover it exactly once."""
    wx0, wy0, wx1, wy1 = window
    boxes = []
    for x0, y0, x1, y1 in pieces:
        x0, y0, x1, y1 = max(x0, wx0), max(y0, wy0), min(x1, wx1), min(y1, wy1)
        if x0 < x1 and y0 < y1:
            boxes.append((x0, y0, x1, y1))
    xs = sorted({wx0, wx1, *(b[0] for b in boxes), *(b[2] for b in boxes)})
    ys = sorted({wy0, wy1, *(b[1] for b in boxes), *(b[3] for b in boxes)})
    n = len(ys)
    diff = [[0] * (n + 1) for _ in xs]
    for x0, y0, x1, y1 in boxes:
        i0, i1 = bisect_left(xs, x0), bisect_left(xs, x1)
        j0, j1 = bisect_left(ys, y0), bisect_left(ys, y1)
        diff[i0][j0] += 1; diff[i0][j1] -= 1; diff[i1][j0] -= 1; diff[i1][j1] += 1
    column = [0] * (n + 1)
    for i in range(len(xs) - 1):
        run = 0
        for j in range(n - 1):
            column[j] += diff[i][j]
            run += column[j]
            assert run == 1, (xs[i], ys[j], run)
        column[n - 1] += diff[i][n - 1]


# --- Sections 1 and 2 -------------------------------------------------------------------------------------------

def notched(w, h, start, terms):
    """Squares (u, v, side) for the quadrant without a w x h corner. start is 'w' (on top) or 'h' (to the right)."""
    out = []
    for i in range(terms):
        if (i % 2 == 0) == (start == 'w'):
            out.append((0, h, w)); h += w
        else:
            out.append((w, 0, h)); w += h
    return out


def starts(a, b, c):
    if c + 3 * a < 2 * b:
        return 'L', 'L', 'x1|x2 y1 x3 y2 x4'
    if c + 3 * a == 2 * b:
        return 'S', 'S', 'x1 y1 x2|x3 y2 x4 y3 x5'
    if b > 2 * a:
        return 'L', 'S', 'y1 x1|x2 y2 x3 y3 x4'
    if c + a < 2 * b:
        return 'L', 'L', 'x1 x2 y1 y2|x3 y3 x4 y4 x5'
    if c + a == 2 * b:
        return 'S', 'S', 'x1 y1 x2 x3 y2 y3|x4 y4 x5 y5 x6'
    return 'L', 'L', '|x1 y1 x2 y2 x3'


def two_lists(a, b, c, terms=40):
    p, q, order = starts(a, b, c)
    X = notched(c + a, c - b, 'w' if p == 'L' else 'h', terms)
    Y = notched(c + b, c - a, 'w' if q == 'L' else 'h', terms)
    return X, Y, order


def check_three():
    seen = set()
    for a, b, c in combinations(range(1, 80, 2), 3):
        X, Y, order = two_lists(a, b, c)
        x, y = [s for _, _, s in X], [s for _, _, s in Y]
        value = lambda name: (x if name[0] == 'x' else y)[int(name[1:]) - 1]
        values = [value(t) for t in order.replace('|', ' ').split()]
        assert values == sorted(set(values))
        first = order.split('|')[1].split()          # x_i y_j x_{i+1} y_{j+1} x_{i+2}
        assert [t[0] for t in first] == list('xyxyx')
        assert not set(x) & set(y) and all(s % 2 == 0 for s in x + y)
        assert all(v[i + 2] == v[i] + v[i + 1] for v in (x, y) for i in range(38))
        seen.add(order)
        if c <= 15:
            t = 3 * c
            boxes = [square(-a, c - a, a), square(0, 0, c), square(c, 0, b),
                     (-INF, c - a, -a, INF), (c + b, -INF, INF, b)]
            boxes += [square(u - a, v + b, s) for u, v, s in X]
            boxes += [(c + b - u - s, c - a - v - s, c + b - u, c - a - v) for u, v, s in Y]
            partition(boxes, (-t, -t, t, t))
    assert len(seen) == 6
    X, Y, _ = two_lists(1, 5, 7)
    longer = [notched(8, 2, 'w', 9), notched(12, 6, 'w', 9)]
    assert longer[0][2][2] == longer[1][1][2] == 18
    a, b, c, d = 33, 65, 98, 163                     # sides attached to a 32 x 33 rectangle
    assert (32 + a, a + b, b + c) == (b, c, d)


# --- Sections 3 and 4 -------------------------------------------------------------------------------------------

def block(numbers):
    """Squares and gaps of the block of an odd number of odd squares: (width, height, squares, gaps)."""
    numbers = sorted(numbers)
    m = len(numbers) // 2
    V, P = numbers[:m], numbers[m:]
    width, height = sum(P) - sum(V), sum(numbers)
    squares, gaps, left, y = [square(0, 0, P[0])], [], 0, P[0]
    for i in range(m):
        right = left + P[i]
        gaps.append((right, y - P[i], width, y + V[i]))
        left = right - V[i]
        squares.append(square(left, y, V[i]))
        gaps.append((0, y, left, y + V[i] + P[i + 1]))
        y += V[i]
        squares.append(square(left, y, P[i + 1]))
        y += P[i + 1]
    assert left + P[m] == width and y == height
    return width, height, squares, gaps


def shift(boxes, x, y):
    return [(a + x, b + y, c + x, d + y) for a, b, c, d in boxes]


def figure(part1, part2):
    """Squares, gaps, and the pieces that fill the rest of the plane, for two parts with equal sums."""
    H = sum(part1)
    if len(part1) % 2:
        D, _, s1, g1 = block(part1)
        E, _, s2, g2 = block(part2)
        W = D + E
        rest = [(-INF, -INF, 0, H), (0, -INF, INF, 0), (W, 0, INF, INF), (-INF, H, W, INF)]
        return s1 + shift(s2, D, 0), g1 + shift(g2, D, 0), rest
    if min(part1) > min(part2):
        part1, part2 = part2, part1
    a, b = min(part1), min(part2)
    D, h1, s1, g1 = block([x for x in part1 if x != a])
    E, h2, s2, g2 = block([x for x in part2 if x != b])
    assert h1 == H - a and h2 == H - b
    x = D + b + a
    squares = s1 + [square(D, 0, b), square(D + b, b - a, a)] + shift(s2, x, b - a)
    gaps = g1 + shift(g2, x, b - a) + [(D, b, D + a + b, H - a)]
    R, J, W = D + b, b - a, x + E
    rest = [(-INF, -INF, 0, H - a), (-INF, H - a, W, INF), (W, J, INF, INF)]
    rest += [(u, J - v - s, u + s, J - v) for u, v, s in notched(R, J, 'w', 24)]
    return squares, gaps, rest


def check_even():
    random = Random(3)
    kinds = ((1, 3), (2, 2), (1, 5), (3, 3), (2, 4), (4, 4), (3, 5), (2, 6))
    done = dict.fromkeys(kinds, 0)
    while min(done.values()) < 40:
        p, q = random.choice(kinds)
        numbers = random.sample(range(1, 121, 2), p + q - 1)
        part1, part2 = numbers[:p], numbers[p:]
        last = sum(part1) - sum(part2)
        if last <= 0 or last in numbers:
            continue
        part2.append(last)
        numbers.append(last)
        numbers.sort()
        gap = min(y - x for x, y in zip(numbers, numbers[1:]))
        squares, gaps, rest = figure(part1, part2)
        assert sorted(x1 - x0 for x0, _, x1, _ in squares) == numbers
        for x0, y0, x1, y1 in gaps:
            assert (x1 - x0) % 2 == (y1 - y0) % 2 == 0 and min(x1 - x0, y1 - y0) >= gap
            assert max(x1 - x0, y1 - y0) <= (p + q) * max(numbers)
        assert len(gaps) <= 2 * (p + q)
        t = 3 * sum(numbers)
        partition(squares + gaps + rest, (-t, -t, t, t))
        done[p, q] += 1


def four(a, b, c, d):
    if d == b + c - a:
        squares = [square(0, 0, d), square(d, 0, b), square(d + b, b - a, a), square(d + a + b, b - a, c)]
        gap, R, J, W = (d, d - (c - a), d + a + b, d), d + b, b - a, d + a + b + c
    else:
        assert d == a + b + c
        squares = [square(0, 0, d), square(d, 0, c), square(d + c - a, c, a), square(d + c - a, a + c, b)]
        gap, R, J, W = (d, d - (a + b), d + c - a, d), d + c, a + c, d + c - a + b
    rest = [(-INF, -INF, 0, d), (-INF, d, W, INF), (W, J, INF, INF)]
    rest += [(u, J - v - s, u + s, J - v) for u, v, s in notched(R, J, 'w', 24)]
    assert R % 2 == J % 2 == 0 and c - a < R
    return squares, gap, rest


def check_four():
    count = {}
    N = 121
    for a, b, c in combinations(range(1, N, 2), 3):
        for d in (b + c - a, a + b + c):
            if d <= N:
                count[d] = count.get(d, 0) + 1
            if c <= 17:
                squares, gap, rest = four(a, b, c, d)
                t = 5 * d
                partition(squares + [gap] + rest, (-t, -t, t, t))
    total = sum(count.values())
    assert abs(total - N ** 3 / 72) < N ** 2, total
    # signs: the two relations are the only ones
    for q in combinations(range(1, 40, 2), 4):
        a, b, c, d = q
        zero = any(a * e + b * f + c * g + d == 0 for e in (-1, 1) for f in (-1, 1) for g in (-1, 1))
        assert zero == (d == b + c - a or d == a + b + c)
    wall = lambda a, b, c: 6 * (a + b) <= (c - a + 1) * (c - a + 2)
    assert not wall(3, 5, 7) and wall(1, 3, 5)
    for t in range(2, 60, 2):
        assert 6 * sum(i * i for i in range(2, t + 1, 2)) == t * (t + 1) * (t + 2)
    N = 40001                                        # the family of quadruples that do not fit
    a, g = N // 6 | 1, 20
    assert not wall(a, a + g, a + 2 * g) and 3 * a + 3 * g <= N


# --- Section 5 --------------------------------------------------------------------------------------------------

def chain(small, large):
    """Corners of the squares, and the two boundaries as (x, level) lists, in the original lengths."""
    A, B, squares = [0], [0], [square(0, 0, small[0])]
    for i, u in enumerate(large):
        X = A[i] + small[i]
        squares.append(square(X, B[i], u))
        A.append(X + u)
        B.append(B[i] + u - small[i + 1])
        squares.append(square(A[-1], B[-1], small[i + 1]))
    return A, B, squares


def check_chain():
    random = Random(5)
    for trial in range(400):
        j = random.randint(2, 4)
        k = 2 * j + 1
        M = 40 * k
        first = trial % 2                            # 1: a small first large square, so that step 1 is needed
        numbers = random.sample(range(1, 2 * M if first else 9 * M, 2), j + 2)
        large = sorted(random.sample(range(16 * M + 1, 16 * M * 4 ** random.randint(1, 5), 2), j - 1))
        numbers.sort()
        large = [numbers.pop()] + large
        if not first and large[0] < 2 * M:
            continue
        random.shuffle(numbers)
        if numbers[0] < numbers[1]:
            numbers[0], numbers[1] = numbers[1], numbers[0]
        small = numbers
        A, B, squares = chain(small, large)
        X = [A[i] + small[i] for i in range(j + 1)]
        T = [B[i] + small[i] for i in range(j + 1)]
        pieces = squares + [(-INF, -INF, 0, T[0]), (X[j], B[j], INF, INF)]
        h = [(large[i] - small[i]) // 2 for i in range(j)]
        w = [(large[i] + small[i + 1]) // 2 for i in range(j)]
        l = [(small[i] + large[i]) // 2 for i in range(j)]
        g = [(large[i] - small[i + 1]) // 2 for i in range(j)]
        # step 1. (px, pz) is the foot of the first rise of U, qz the level of the first run of L, halved lengths
        px, pz, qz, used = 0, 0, 0, []
        if first:
            a, b, c = small[1], small[0], large[0]
            p, q, _ = starts(a, b, c)
            assert max(h[0], w[0], l[0], g[0]) < 2 * M
            turn = p == 'L'
            while min(h[0], w[0]) < M:
                s = w[0] if turn else h[0]
                used.append(s)
                if turn:                             # on top of the run
                    pieces.append(square(X[0] + 2 * px, T[0] + 2 * h[0], 2 * s))
                    h[0] += s; h[1] -= s
                else:                                # to the left of the rise
                    px -= s
                    pieces.append(square(X[0] + 2 * px, T[0], 2 * s))
                    w[0] += s
                turn = not turn
            turn = q == 'L'
            while min(l[0], g[0]) < M:
                s = l[0] if turn else g[0]
                used.append(s)
                if turn:                             # below the run
                    qz -= s
                    pieces.append(square(0, 2 * qz, 2 * s))
                    g[0] += s
                else:                                # to the right of the rise
                    pieces.append(square(2 * l[0], 2 * qz, 2 * s))
                    l[0] += s; l[1] -= s
                turn = not turn
            assert len(set(used)) == len(used)
            assert all(M <= v <= 4 * M for v in (h[0], w[0], l[0], g[0]))
            assert h[1] > 0 and 4 * l[1] >= large[1]
        # step 2
        a = [sum(l[:i + 1]) for i in range(j)]
        assert a[0] >= M and all(4 * k * l[i] >= a[i] for i in range(j))
        level = lambda x: sum(g[i] for i in range(j) if a[i] <= x)
        assert all(level(v) <= 4 * v for v in a)
        S, old = M, None
        while True:
            runs = [i for i in range(j) if large[i] < 4 * S]
            assert runs == list(range(len(runs)))
            WS = sum(w[i] for i in runs)
            top = 4 * k * S
            r = next(x for x in range(S, 5 * S // 4 + 1) if all(10 * k * abs(x - v) >= S for v in a))
            U, L = [], []
            if old is None:
                U.append((-S, 0, 0, top))
                fresh, start = runs, 0
            else:
                U += [(-S, 0, -S // 2, top), (-S // 2, old[1], old[0], top)]
                L.append((0, -S, old[2], -S // 2))
                fresh, start = runs[old[3]:], old[2]
            for i in fresh:
                x = sum(w[:i])
                U.append((x, sum(h[:i + 1]), x + w[i], top))
            cuts = [start] + [v for v in a if start < v < r] + [r]
            L += [(x, -S, y, level(x)) for x, y in zip(cuts, cuts[1:])]
            assert len(U) + len(L) <= 2 * k
            for x0, y0, x1, y1 in U + L:
                for side in (x1 - x0, y1 - y0):
                    assert S <= 20 * k * side and side <= 4 * k * S
            pieces += [(X[0] + 2 * (x0 + px), T[0] + 2 * y0, X[0] + 2 * (x1 + px), T[0] + 2 * y1) for x0, y0, x1, y1 in U]
            pieces += [(2 * x0, 2 * (y0 + qz), 2 * x1, 2 * (y1 + qz)) for x0, y0, x1, y1 in L]
            old = (WS, top, r, len(runs))
            if len(runs) == j and r > 2 * a[-1] and S > 4 * max(large):
                break
            S *= 2
        t = S // 2
        partition(pieces, (-t, -t, t, t))


# --- Sections 8 and 9 -------------------------------------------------------------------------------------------

def check_columns():
    """The tiling in which the squares 2 and 3 do not fill a rectangle although all others are at least 5."""
    l, m, p, q = 2, 3, 2, 3
    squares, x, y, last = [square(0, 0, 2), square(2, 0, 3)], 0, 0, 3
    for _ in range(40):
        assert 0 < q - p < l < m
        W = l + m
        y -= W
        sides = [W, p + W, q + W]
        squares += [square(x, y, W), square(x - p - W, y, p + W), square(x + W, y, q + W)]
        x -= p + W
        p, q, l, m = p + W, q + W, l + p + W, m + q + W
        squares += [square(x, y + p, l), square(x + l, y + q, m)]
        sides += [l, m]
        assert sides == sorted(set(sides)) and sides[0] > last
        last, p, q = m, p + l, q + m
    partition(squares, (-10 ** 6, -10 ** 6, 10 ** 6, 10 ** 6))
    assert [s[2] - s[0] for s in squares[:8]] == [2, 3, 5, 7, 8, 9, 11, 20]


def check_dissection():
    small = [(0, 0, 18), (18, 0, 14), (18, 14, 4), (22, 14, 10), (0, 18, 15), (15, 18, 7), (22, 24, 1), (23, 24, 9), (15, 25, 8)]
    partition([square(*s) for s in small], (0, 0, 32, 33))
    assert sorted(s for _, _, s in small if s % 2) == [1, 7, 9, 15]
    a, b, c = 1, 129, 131
    # b at the lower left, then a, then c. The gaps are (b-a) x (c+a) and (c-a) x (b+a)
    squares = [square(0, 0, b), square(b - a, b, a), square(b - a, a + b, c), square(b, 0, 130)]
    squares += [square(4 * x, b + 4 * y, 4 * s) for x, y, s in small]
    partition(squares, (0, 0, b + c - a, a + b + c))
    assert (b + c - a, a + b + c) == (259, 261)
    sides = [s[2] - s[0] for s in squares]
    assert len(set(sides)) == len(sides) and sorted(s for s in sides if s % 2) == [a, b, c]
    k = lambda a, b: (b - a) // 2
    for a, b, c in combinations(range(1, 60, 2), 3):   # inequality (area) implies (b-a)^2 >= 2c
        if 3 * (c + a) <= (k(a, b) + 1) * (2 * k(a, b) + 1):
            assert (b - a) ** 2 >= 2 * c


# --- Section 10 -------------------------------------------------------------------------------------------------

def check_steps():
    random = Random(10)
    for _ in range(60):
        K = random.randrange(1001, 2001, 2)
        D, M = K * random.randint(1, 3), random.randrange(50, 5000)
        w = D * K * M
        near = lambda q: (2 * q.numerator + q.denominator) // (2 * q.denominator)
        centre = [near(Q(48 * K, 100)), near(Q(52 * K, 100))]
        z = [random.randrange(M)]
        for _ in range(12):
            z.append(2 * z[-1] % M)
        x = [D * (centre[i % 2] * M + z[i]) for i in range(13)]
        L, R = max(0, 2 * (x[1] - x[0])), max(0, 2 * (x[0] - x[1]))
        pieces, base, tops = [], [(0, 0, x[1], L), (x[1], 0, w, R)], []
        for i in range(1, 12):
            assert L - R == 2 * (x[i] - x[i - 1])
            beta = Q(5 * x[i] - 2 * x[i - 1] - 2 * x[i + 1], w)
            assert Q(29, 100) <= beta <= Q(71, 100) and (beta * K).denominator == 1
            assert all(Q(47, 100) * w <= v <= Q(53, 100) * w for v in (x[i], w - x[i]))
            assert Q(3, 100) * w <= abs(x[i + 1] - x[i]) <= Q(5, 100) * w
            a, b = (1 - beta) * x[i], beta * (w - x[i])
            assert a.denominator == b.denominator == 1
            old = max(L, R)
            pieces += [(0, L, x[i], L + int(a)), (x[i], R, w, R + int(b))]
            L, R = L + int(a), R + int(b)
            e = x[i + 1] - x[i]
            assert L - R == 2 * e
            pieces.append((x[i], R, x[i + 1], L) if e > 0 else (x[i + 1], L, x[i], R))
            assert Q(w, 10) <= max(L, R) - old <= w
            for (x0, y0, x1, y1), y in zip(pieces[-3:], (
                    centre[i % 2] * M + z[i], (K - centre[i % 2]) * M - z[i], abs((centre[1 - i % 2] - centre[i % 2]) * M + z[i + 1] - z[i]))):
                assert x1 - x0 == D * y and (y1 - y0) % y == 0 and (y - z[i]) % M * ((y + z[i]) % M) == 0
        end = min(L, R)
        partition([p for p in base if p[1] < p[3]] + pieces, (0, 0, w, end))


if __name__ == '__main__':
    for test in (check_three, check_even, check_four, check_chain, check_columns, check_dissection, check_steps):
        test()
        print(test.__name__[6:], 'ok')
