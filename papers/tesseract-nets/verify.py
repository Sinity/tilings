"""Finite checks for the tesseract net partitions. Run python3 -IB verify.py."""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

HERE = Path(__file__).parent
PHI = (1, 2, 4)
AXES = tuple(product(permutations(range(3)), product((-1, 1), repeat=3)))


def images(t):
    for (a, b, c), (u, v, w) in AXES:
        yield [(u*p[a], v*p[b], w*p[c]) for p in t]


def normalized(t):
    a, b, c = map(min, zip(*t))
    return tuple(sorted((x-a, y-b, z-c) for x, y, z in t))


def check_universe(nets):
    # All choices of a parent for each facet other than +4.
    facets = (1, -1, 2, -2, 3, -3, -4, 4)
    options = [[u for u in facets if abs(u) != abs(v)] for v in facets[:-1]]
    trees, oriented = 0, set()
    for parents in product(*options):
        children = {v: [] for v in facets}
        for v, u in zip(facets, parents):
            children[u].append(v)
        queue = [4]
        for u in queue:
            queue.extend(children[u])
        if len(queue) != 8:
            continue
        trees += 1
        pos, frame = {4: (0, 0, 0)}, {4: (1, 2, 3)}
        for u in queue:
            for v in children[u]:
                s = 1 if v in frame[u] else -1
                j = frame[u].index(s*v)
                p, f = list(pos[u]), list(frame[u])
                p[j] += s
                f[j] = -s*u
                pos[v], frame[v] = tuple(p), tuple(f)
        assert len(set(pos.values())) == 8
        oriented.add(normalized(pos.values()))
    assert trees == 82944 and len(oriented) == 10368
    assert len(nets) == 261
    for t in nets.values():
        assert len(t) == 8 and all(len(p) == 3 for p in t)
        orbit = {normalized(r) for r in images(t)}
        assert orbit <= oriented
        oriented -= orbit
    assert not oriented
    print("82944 labelled trees, 10368 images up to translation, 261 free nets")


def check_patch(t, n, weights=PHI, cyclic=False):
    assert len(t) == n
    a, b, c = weights
    levels = [a*x+b*y+c*z for x, y, z in t]
    if cyclic:
        levels = [h % n for h in levels]
    assert sorted(levels) == list(range(n))
    cells = set(t)
    todo, seen = [t[0]], {t[0]}
    for p in todo:
        for i, s in product(range(3), (-1, 1)):
            q = p[:i] + (p[i]+s,) + p[i+1:]
            if q in cells and q not in seen:
                todo.append(q)
                seen.add(q)
    assert len(seen) == n


def join(a, b):
    # Both lists already project onto intervals starting at zero.
    if not a:
        return b
    key = lambda p: p[0]+2*p[1]+4*p[2]
    x, y, z = max(a, key=key)
    u, v, w = min(b, key=key)
    return a + [(i+x+1-u, j+y-v, k+z-w) for i, j, k in b]


def check_frozen():
    data = (HERE / "nets.txt").read_bytes()
    assert sha256(data).hexdigest() == "198b8e0aade45d965b31082980ce5d87d184523d45cc6a5ca3e997bc70852de8"
    nets = {i: [tuple(map(int, p.split(","))) for p in row.split()]
            for i, row in enumerate(data.decode("ascii").splitlines(), 1)}
    check_universe(nets)
    example = sorted((x+2*y+4*z, tag) for tag, i in zip("ABC", (1, 2, 3))
                     for x, y, z in nets[i])
    assert "".join(tag for h, tag in example) == "AAAAAAABABBBBBCBCCCBCCCC"
    whole = []
    for i in range(1, 262, 3):
        triple = nets[i] + nets[i+1] + nets[i+2]
        check_patch(triple, 24)
        whole = join(whole, triple)
    check_patch(whole, 2088)
    print("87 frozen triples, 2088 consecutive levels in the full assembly")
    return nets


def profiles(nets, weights, modulus=None):
    """All injective patterns beginning at zero, with one lift each."""
    a, b, c = weights
    out = {}
    for i, t in nets.items():
        out[i] = {}
        for r in images(t):
            levels = {a*x+b*y+c*z: (x, y, z) for x, y, z in r}
            if len(levels) < 8:
                continue
            if modulus:
                levels = {v % modulus: p for v, p in levels.items()}
                if len(levels) < 8:
                    continue
            for h in levels if modulus else [min(levels)]:
                shifted = {(v-h) % modulus if modulus else v-h: p
                           for v, p in levels.items()}
                pattern = tuple(sorted(shifted))
                out[i][pattern] = [shifted[v] for v in pattern]
    return out


def cover(patterns, ids, holes):
    """Choose one pattern per ID, translated to cover exactly the holes."""
    if not ids:
        return []
    m = min(holes)
    for i in sorted(ids):
        for p in patterns[i]:
            if p[-1]+m > max(holes):
                continue
            used = {h+m for h in p}
            if used <= holes:
                rest = cover(patterns, ids-{i}, holes-used)
                if rest is not None:
                    return [(i, p, m)] + rest
    return None


def parse(text):
    return [tuple(map(int, word.split(","))) for word in text.split()]


def read(filename):
    return parse((HERE / filename).read_text("ascii"))


def check_partition(nets, parts, weights, counts, cyclic=False):
    assert weights[0] == 1
    assert sorted(i for part in parts for i in part) == list(range(1, 262))
    singles, pairs, triples = counts
    assert sorted(map(len, parts)) == [1]*singles + [2]*pairs + [3]*triples
    whole = []
    for part in parts:
        n = 8*len(part)
        patterns = profiles({i: nets[i] for i in part}, weights, n if cyclic else None)
        plan = cover(patterns, set(part), set(range(n)))
        assert plan is not None
        placed = {}
        for i, p, m in plan:
            r = patterns[i][p]
            x, y, z = r[0]
            a, b, c = placed[m-1] if m else (-1, 0, 0)
            for h, (u, v, w) in zip(p, r):
                placed[m+h] = (u+a+1-x, v+b-y, w+c-z)
        block = list(placed.values())
        check_patch(block, n, weights, cyclic)
        if not cyclic:
            whole = join(whole, block)
    if not cyclic:
        check_patch(whole, 2088)
    print("Cyclic" if cyclic else "Interval", weights, len(parts), "blocks", counts)


def check_optima(nets):
    example = profiles({i: nets[i] for i in (1, 31)}, PHI)
    assert (0, 1, 2, 3, 4, 5, 7, 8) in example[1]
    assert (0, 3, 4, 5, 6, 7, 8, 9) in example[31]
    parts = read("blocks.txt")
    check_partition(nets, parts, PHI, (21, 111, 6))

    # Two local changes, each preserving the number of blocks.
    for remove, add, counts in [
        ("138 68,186,208", "68,138 186,208", (20, 113, 5)),
        ("7 85,108 102,241 40,204 195,215 44,59,141 56,60,117",
         "102,117 85,141 60,215 40,241 59,204 7,195 44,56,108", (19, 115, 4))
    ]:
        for part in parse(remove):
            parts.remove(part)
        parts.extend(parse(add))
        check_partition(nets, parts, PHI, counts)


def outside_pairs(patterns, singles):
    # The first net contains level 0. Normalize its complement for the second.
    owners = defaultdict(set)
    for i in patterns:
        for p in patterns[i]:
            if p[-1] < 16:
                owners[p].add(i)
    possible = set(singles)
    for p, left in owners.items():
        gap = set(range(16)) - set(p)
        q = tuple(sorted(x-min(gap) for x in gap))
        for i in left:
            for j in owners.get(q, ()):
                if i != j:
                    possible.update((i, j))
    return patterns.keys()-possible


def check_bounds(nets):
    # Row 2 contains the six neighbours of a cell.
    center = (1, 1, 2)
    assert sum(sum(abs(x-y) for x, y in zip(center, p)) == 1 for p in nets[2]) == 6
    assert center in nets[2]
    # For c >= 8, three consecutive cells on the c axis span >= 16.
    def straight(t, j):
        return any(all(p[:j]+(p[j]+s,)+p[j+1:] in t for s in (-1, 1)) for p in t)

    assert sum(all(straight(t, j) for j in range(3)) for t in nets.values()) == 15
    tested = {}
    for w in combinations(range(1, 8), 3):
        patterns = profiles(nets, w)
        if not all(patterns.values()):
            continue
        singles = {i for i in patterns if tuple(range(8)) in patterns[i]}
        isolated = outside_pairs(patterns, singles)
        s, d = len(singles), len(isolated)
        tested[w] = (s, d)
        if d < 10:
            # At least four isolated rows that cannot share a triple in pairs.
            assert isolated == {PHI: {2, 5, 8, 56},
                                (1, 2, 5): {2, 24, 33, 56, 147, 171},
                                (2, 3, 4): {77, 83, 104, 113}}[w]
            witnesses = isolated - {171} if w == (1, 2, 5) else isolated
            assert len(witnesses) >= 4
            for i, j in combinations(witnesses, 2):
                other = {p for k in nets.keys()-{i, j} for p in patterns[k]}
                options = {0: other, i: patterns[i], j: patterns[j]}
                assert cover(options, set(options), set(range(24))) is None
        if w != PHI:
            assert s <= 13 or (s == 15 and d >= 4) or (s == 17 and d >= 18)
            assert (261+s-(d+2)//3)//2 < 138
            continue
        # Exclude a block of weight < 2 (single-capable 2, marked 0, rest 1).
        marked = {2, 5, 8, 44, 68}
        assert marked.isdisjoint(singles)
        others = patterns.keys() - marked - singles
        patterns[0] = {p for j in others for p in patterns[j]}
        for k in range(1, 7):
            for ids in combinations(marked | {0}, k):
                assert cover(patterns, set(ids), set(range(8*k))) is None
        assert 2*s + len(others) == 277
        print("No block of weight below 2. Total weight 277")
    assert len(tested) == 26
    assert {w: v for w, v in tested.items() if v[0] >= 14 or v[1] < 10} == {
        PHI: (21, 4), (1, 2, 5): (15, 6), (1, 3, 5): (17, 18), (2, 3, 4): (15, 4)
    }
    print("26 of 35 pass injectivity. Cases with at least 14 singles:")
    for w, (s, d) in tested.items():
        if s >= 14:
            print(w, s, "singles,", d, "excluded from singles and pairs")


def check_cyclic_bounds(nets):
    # Singleton mod 8: signs reduce each nonzero coefficient to 1..4.
    singles = {}
    for w in combinations_with_replacement(range(1, 5), 3):
        patterns = profiles(nets, w, 8)
        singles[w] = {i for i in patterns if patterns[i]}
    assert max(map(len, singles.values())) == 50
    assert len(singles[PHI]) == 33
    assert {(7,), (14,)} <= set(read("pairs.txt"))
    test = profiles({i: nets[i] for i in (7, 14)}, PHI, 16)
    assert cover(test, {7, 14}, set(range(16))) is None
    # Row 2 in a single or pair requires all six neighbours distinct
    # and noncentral mod 16. Test the forms that could beat 147 blocks.
    exceptional = 0
    for w in combinations(range(1, 8), 3):
        reduced = tuple(sorted(min(a, 8-a) for a in w))
        eligible = singles[reduced]
        if len(eligible) > 33:
            exceptional += 1
            assert outside_pairs(profiles(nets, w, 16), eligible)
    assert exceptional == 20
    print("Cyclic: at most 50 singles. All 20 cases above 33 fail for singles and pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    family = check_frozen()
    check_optima(family)
    check_bounds(family)
    check_partition(family, read("pairs.txt"), PHI, (33, 114, 0), cyclic=True)
    check_partition(family, read("cyclic.txt"), (1, 2, 10), (50, 104, 1), cyclic=True)
    check_cyclic_bounds(family)
