#!/usr/bin/env python3
"""Exact checks for Section 5 of "One square of each size" (greedy colours of touching squares).

Usage: python3 squares_check.py [H]    checks the construction for h = 3, ..., H (default 20)
Standard library only, exact integers. A square is (left, top, side), with depth
positive downwards. The proof is in the paper and does not depend on this program.
"""
import random
import sys


def fib(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def build(h, rng, unit=10 ** 15):
    """The squares in the order of placement, the first one being the extra square E.

    All free lengths are multiples of 1/unit. The result is multiplied by unit."""
    beta = 20 * h
    path, inner = [], []

    def leaf(square, position):
        if path:
            (x, y, s), colour = path[-1]
            x += s
            if x < square[0]:                       # a gap, filled by one or two squares
                y += s - unit // 4
                if colour == 2:
                    small = rng.randrange(1, unit // 4)
                    path.append(((x, y, small), 1))
                    x += small
                path.append(((x, y, square[0] - x), 2))
        path.append((square, position))

    def row(m, right, top):
        sides = [(beta ** m + m - i) * unit + rng.randrange(1 - unit // 8, unit // 8) for i in range(1, m + 1)]
        x = right - sum(sides)
        for i, s in enumerate(sides, 1):
            if i < 3:
                leaf((x, top, s), i)
            else:
                row(i - 2, x + s, top + s)
                inner.append((x, top, s))
            x += s

    row(h - 1, 0, 0)
    left = path[0][0][0]
    inset, over, small = (rng.randrange(1, unit) for _ in range(3))
    side = -left - inset + over
    last = (left + inset, -side, side)
    return [(left - small, unit, small)] + [square for square, _ in path] + inner + [last]


def contacts(squares):
    """Pairs with a common boundary segment. Fails on overlaps and on contacts in a single point."""
    active, pairs = [], []
    for j in sorted(range(len(squares)), key=lambda j: squares[j]):
        x, y, s = squares[j]
        active = [i for i in active if squares[i][0] + squares[i][2] >= x]
        for i in active:
            u, v, t = squares[i]
            dx, dy = min(x + s, u + t) - max(x, u), min(y + s, v + t) - max(y, v)
            if dy < 0:
                continue
            assert min(dx, dy) == 0 < max(dx, dy), "overlap or point contact"
            pairs.append((min(i, j), max(i, j)))
        active.append(j)
    return pairs


def first_fit(squares, pairs, start=None):
    before = [[] for _ in squares]
    for i, j in pairs:
        before[j].append(i)
    colours = []
    for j, seen in enumerate(before):
        assert seen or j == 0, "not connected"
        used = {colours[i] for i in seen}
        c = start if start and j == 0 else 1
        while c in used:
            c += 1
        colours.append(c)
    return colours


# The example in Figure 1: eleven squares and the colour 5.
EXAMPLE = [(-228, 0, 60), (-168, 0, 58), (-110, 57, 7), (-103, 57, 33), (-70, 56, 16), (-54, 71, 17),
           (-37, 54, 19), (-18, 54, 18), (-110, 0, 56), (-54, 0, 54), (-223, -229, 229)]


def main(top):
    assert first_fit(EXAMPLE, contacts(EXAMPLE)) == [1, 2, 1, 2, 1, 2, 1, 2, 3, 4, 5]
    assert len({s for *_, s in EXAMPLE}) == 11
    rng = random.Random(28)
    for h in range(3, top + 1):
        squares = build(h, rng)
        assert len({s for *_, s in squares}) == len(squares), "equal sides"
        assert all(x > squares[0][0] for x, *_ in squares[1:])
        pairs = contacts(squares)
        for start in (1, 2, 7):                     # E may have any colour
            assert first_fit(squares, pairs, start)[-1] == h
        assert [p for p in pairs if p[0] == 0] == [(0, 1)]
        without = [(i - 1, j - 1) for i, j in pairs if i > 0]
        assert first_fit(squares[1:], without)[-1] == h
        assert len(squares) - 1 == fib(h + 2) - 1 - h % 2
        print("h =", h, " squares:", len(squares) - 1)
    print("all tests passed")


if __name__ == "__main__":
    main(int(sys.argv[1]) if sys.argv[1:] else 20)
