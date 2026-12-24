"""Check the finite inputs for the weighted tiling and separation lemmas.

Run python3 verify.py in any directory with the two data files beside this
script. Python 3.9 or newer suffices. All checks use exact integer arithmetic.

astra-pattern-tiles.txt has square headers (width, count, order, page).
Order and page refer to Stuart Anderson's simple perfect squared squares
catalogues at https://www.squaring.net/sq/ss/spss/o27/spsso27.pdf and the
corresponding o28 and o29 volumes. Zeros denote constructed boards, none
of which are selected for the palettes. picture-unit-tiles.txt has rectangle
headers (width, height, count). These rectangles were obtained from
unit-conductance triangulated grids. After either header come count rows
(left, bottom, side). Only the coordinates are needed to prove the tilings.
"""

from itertools import combinations
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def boards(name, square):
    """Check containment, disjoint interiors, area and perfectness."""
    lines = iter(Path(__file__).with_name(name).read_text(encoding="ascii").splitlines())
    for number, header in enumerate(lines, 1):
        where = f"{name}, board {number}"
        if square:
            w, count, order, page = map(int, header.split())
            h = w
            require((order == page == 0) or
                    (order == count and order in (27, 28, 29) and page > 0),
                    f"{where}: invalid source fields")
        else:
            w, h, count = map(int, header.split())
        require(min(w, h) > 0 and count >= 2, f"{where}: invalid dimensions or count")
        cells = []
        for _ in range(count):
            x, y, side = map(int, next(lines, "").split())
            require(0 <= x < x + side <= w and 0 <= y < y + side <= h,
                    f"{where}: invalid tile {(x, y, side)}")
            cells.append((x, y, side))
        sides = [s for x, y, s in cells]
        require(len(set(sides)) == count, f"{where}: repeated size")
        require(sum(s*s for s in sides) == w*h, f"{where}: wrong area")
        for (x, y, s), (u, v, t) in combinations(cells, 2):
            require(x+s <= u or u+t <= x or y+s <= v or v+t <= y,
                    f"{where}: overlapping interiors")
        yield w, sides


# The choice used in the proof and in Lean (Templates.pick). For each palette, 33 template
# numbers for the group j = 0 and 33 others for every group j >= 1. Templates are numbered
# from 0 in file order, counting only the 227 with prime width between 200 and 2010.
CHOICE = [
    ([
      3, 9, 12, 18, 33, 45, 51, 54, 72, 75, 78, 90, 108, 114, 117, 141, 156, 159, 165,
      168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198, 201, 204, 207],
     [
      0, 6, 15, 21, 24, 27, 30, 42, 48, 57, 60, 63, 66, 81, 84, 87, 93, 96, 99, 102,
      105, 111, 120, 123, 126, 129, 132, 135, 144, 147, 150, 153, 162]),
    ([
      1, 4, 7, 10, 13, 22, 37, 40, 43, 67, 73, 82, 88, 91, 97, 109, 118, 139, 172, 175,
      178, 181, 187, 190, 193, 196, 199, 202, 205, 208, 211, 214, 217],
     [
      16, 19, 28, 31, 34, 49, 55, 58, 61, 64, 70, 76, 79, 85, 94, 106, 112, 115, 121,
      124, 127, 130, 133, 136, 142, 145, 148, 151, 157, 160, 163, 166, 169]),
    ([
      11, 17, 26, 32, 35, 44, 47, 53, 65, 83, 89, 125, 131, 137, 140, 143, 146, 152,
      167, 170, 173, 176, 179, 182, 185, 188, 191, 194, 197, 200, 203, 206, 209],
     [
      2, 8, 14, 20, 29, 38, 41, 50, 56, 59, 62, 68, 77, 80, 86, 92, 95, 98, 101, 104,
      107, 110, 113, 116, 119, 122, 128, 134, 149, 155, 158, 161, 164]),
]


def check_choice(fib, templates):
    """All numbers c F_(3j+1) with j < 40 differ, for the 33 + 33 fixed templates."""
    for k, (first, later) in enumerate(CHOICE):
        require(len(first) == len(later) == 33 and len(set(first + later)) == 66,
                f"palette {k}: templates are not 33 + 33 different ones")
        require(all(i % 3 == k for i in first + later), f"palette {k}: foreign template")
        require(all(gcd(templates[i][0], fib[3*j+1]) == 1
                    for i in first + later for j in range(40)),
                f"palette {k}: a width shares a factor with a Fibonacci number")
        denominator = prod(templates[i][0] for i in first + later)
        used, count = set(), 0
        for j in range(40):
            for i in first if j == 0 else later:
                w, sides = templates[i]
                used.update(s * (denominator // w) * fib[3*j+1] for s in sides)
                count += len(sides)
        require(len(used) == count, f"palette {k}: repeated number")
        print(f"Choice {k}: 33 + 33 templates, 40 groups, {count} distinct numbers")


def check_palettes(fib):
    squares = list(boards("astra-pattern-tiles.txt", square=True))
    require(len(squares) == 283, "wrong square count")
    templates = [(w, sides) for w, sides in squares
                 if 200 < w < 2010 and all(w % p for p in range(2, isqrt(w)+1))]
    require(len(templates) == len({w for w, sides in templates}) == 227,
            "expected 227 distinct prime widths")
    require(fib[60] > 2010**2, "insufficient separation beyond round 39")
    check_choice(fib, templates)

    for k, expected in enumerate((36077, 36085, 36121)):
        palette = templates[k::3]
        # Multiply c F_(3j+1) by the same common denominator in every round.
        denominator = prod(w for w, sides in palette)
        normalized = [[s * (denominator // w) for s in sides] for w, sides in palette]
        flat = [v for row in normalized for v in row]
        require(len(set(flat)) == len(flat), f"palette {k}: repeated normalized label")
        used = set()
        for j in range(40):
            chosen = 0
            for row in normalized:
                labels = {v * fib[3*j+1] for v in row}
                if used.isdisjoint(labels):
                    used.update(labels)
                    chosen += 1
                    if chosen == 33:
                        break
            require(chosen == 33, f"palette {k}, round {j}: only {chosen} boards")
        require(len(used) == expected, f"palette {k}: unexpected label count")
        print(f"Palette {k}: {len(palette)} boards, 40 rounds, {len(used)} distinct labels")


def check_anchors(fib):
    rectangles = list(boards("picture-unit-tiles.txt", square=False))
    require(len(rectangles) == 3, "expected three anchors")
    widths = [w for w, sides in rectangles]
    require(all(gcd(a, b) == 1 for a, b in combinations(widths, 2)),
            "anchor widths are not pairwise coprime")
    marks = []
    for w, sides in rectangles:
        require(len(sides) == 97 and max(sides) < w, "invalid anchor inventory")
        marks.extend([w] + sides)

    # Remove every prime supported on a possible template factor or F_1,...,F_400.
    # Unequal residues after stripping rule out s c F_i = t d F_j when i=j
    # or both indices are at most 400. Otherwise the reduced numerator of the
    # larger Fibonacci number divided by the smaller is at least F_200.
    support = lcm(factorial(2010), *fib[1:401])
    residuals = set()
    for mark in marks:
        x = mark
        while True:
            divisor = gcd(x, support)
            if divisor == 1:
                break
            x //= divisor
        require(x not in residuals, f"repeated stripped mark at {mark}")
        residuals.add(x)
    require(fib[200] > max(marks) * 2010**2, "insufficient large-index separation")
    print(f"Anchors: {len(rectangles)} coprime widths, {len(residuals)} distinct stripped marks")


if __name__ == "__main__":
    fibonacci = [0, 1]
    while len(fibonacci) <= 400:
        fibonacci.append(fibonacci[-1] + fibonacci[-2])
    check_palettes(fibonacci)
    check_anchors(fibonacci)
    print("All finite checks passed.")
