"""Verify witnesses for the prime-specific rectangular bounds without catalog data."""

from itertools import combinations
from math import gcd


def verify(width, height, tiles, p, expected):
    assert all(
        0 <= x < x + s <= width and 0 <= y < y + s <= height for x, y, s in tiles
    )
    for (x, y, s), (u, v, t) in combinations(tiles, 2):
        assert x + s <= u or u + t <= x or y + s <= v or v + t <= y
    sides = [s for x, y, s in tiles]
    assert len(sides) == len(set(sides))
    assert gcd(*sides) == 1
    assert sum(s * s for s in sides) == width * height
    assert sum(s % p != 0 for s in sides) == expected
    print(p, expected, width, height, len(tiles), tiles)


def table(width, sides):
    """Read the square sizes in order of the lowest, then leftmost exposed gap."""
    heights = [0] * width
    for s in sides:
        y = min(heights)
        x = heights.index(y)
        assert heights[x : x + s] == [y] * s
        heights[x : x + s] = [y + s] * s
        yield x, y, s


def fill(code, X, Y, factor, transpose=False):
    width, sides = code
    for x, y, s in table(width, sides):
        if transpose:
            x, y = y, x
        yield X + factor * x, Y + factor * y, factor * s


M = 33, [18, 15, 7, 8, 14, 4, 10, 1, 9]
B = 69, [36, 33, 5, 28, 25, 9, 2, 7, 16]
C = 57, [30, 27, 3, 11, 13, 25, 8, 17, 2, 15]
verify(33, 32, list(fill(M, 0, 0, 1)), 7, 7)
verify(69, 61, list(fill(B, 0, 0, 1)), 11, 8)

a, b, c, d = 291, 98, 95, 297
tiles = [
    (0, 0, a + b),
    (a, a + b, b),
    (a + b, c + d, c),
    (a + b, 0, c + d),
    (a, a + 2 * b, b + c),
    (0, a + b, a),
    *fill(M, a + b + c, c + d, 9),
]
verify(a + b + c + d, a + 3 * b + c, tiles, 3, 5)

a, b, c, d = 27239, 158, 45, 26675
A = a + b
tiles = [
    (a, A, b),
    (a, A + a - b - c, b + c),
    (a, A + b, b + c + d),
    (0, A, a),
    (0, 0, A),
    (0, A + a, A + c),
    *fill(M, A, 0, 835, True),
    *fill(C, A + c, A + a - b - c, 485, True),
]
verify(a + b + c + d, 3 * a + 2 * b + c, tiles, 5, 6)
