"""Exact rectangular projection check. Requires seven.py beside this script.
The case with both board dimensions zero modulo p is checked in seven.py.
Run directly with no arguments for all odd primes relevant to k <= 7.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from seven import null, possible, basis
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import comb
from functools import lru_cache


@lru_cache(maxsize=None)
def patterns(k, nz):
    out = []
    for m in range(2, k + int(nz)):
        edges = list(combinations(range(m + 1), 2))
        for intervals in combinations(edges, k):
            d = [0] * (m + 1)
            for a, b in intervals:
                d[a] += 1
                d[b] += 1
            if min(d[1:-1]) < 2 or min(d[0], d[-1]) < 2 - nz:
                continue
            if tuple(sorted((m - b, m - a) for a, b in intervals)) < intervals:
                continue
            masks = {
                sum(1 << i for i, (a, b) in enumerate(intervals) if a <= j < b)
                for j in range(m)
            }
            if nz and not min(masks):
                continue
            if not nz:
                masks.add(0)
            if any((a ^ b).bit_count() == 1 for a, b in combinations(masks, 2)):
                continue
            eq = []
            for mask in masks:
                line = [0] * (m + 1)
                for t, (a, b) in enumerate(intervals):
                    if mask >> t & 1:
                        line[a] -= 1
                        line[b] += 1
                eq.append(line)
            out.append((intervals, tuple(masks), eq, m))
    return out


def signatures(k, p, g):
    # x-axis width normalized q, transverse cut-sum r=g
    grouped = defaultdict(list)
    for A, S, eq, m in patterns(k, g > 0):
        lines = [[1] + [0] * m + [0]] + [line + [g] for line in eq]
        if not g:
            lines.append([0] * m + [1, 1])
        for x in null(lines, p, m + 1):
            v = tuple((x[b] - x[a]) % p for a, b in A)
            if min(v) == 0:
                continue
            grouped[x[-1], g, tuple(sorted(v))].append((A, S, v, tuple(x)))
    return grouped


def combined(k, p):
    C = signatures(k, p, 0)
    C.update(signatures(k, p, 1))
    cnt = Counter()
    for (q, r, V), P in C.items():
        if not r or (q and pow(q, -1, p) < q):
            continue
        inv = pow(q, -1, p) if q else 1
        mul = q or 1
        U = tuple(sorted(i * inv % p for i in V))
        Q = C.get((inv if q else 1, int(q != 0), U), [])
        if not Q:
            continue
        right = []
        for T, S, v, R in Q:
            right.append(
                (T, S, tuple(t * mul % p for t in v), tuple(t * mul % p for t in R))
            )
        a = check(k, q, r, V, P, right)
        if a:
            cnt[q] += len(a)
    print("k,p", k, p, "count", cnt, flush=True)
    return cnt


def check(k, q, r, V, P, Q):
    def sort(T, S, v, R, end):
        ids = sorted(range(k), key=lambda i: v[i])
        assert tuple(v[i] for i in ids) == V
        A = tuple(T[i] for i in ids)
        M = tuple(sum(((s >> i) & 1) << t for t, i in enumerate(ids)) for s in S)
        F = set(possible(A, R, end))
        return A, M, F

    left = [sort(*item, q) for item in P]
    right = [sort(*item, r) for item in Q]
    index = [0] * (1 << k)
    for j, (_, _, F) in enumerate(left):
        for mask in F:
            index[mask] |= 1 << j
    out = []
    for h in permutations(range(k)):
        if tuple(V[i] for i in h) != V:
            continue
        tab = {}

        def tr(mask):
            if mask not in tab:
                tab[mask] = sum(((mask >> i) & 1) << h[i] for i in range(k))
            return tab[mask]

        for B, M, F in right:
            flag = (1 << len(left)) - 1
            for s in M:
                flag &= index[tr(s)]
                if not flag:
                    break
            if not flag:
                continue
            P2 = {tr(u) for u in F}
            while flag:
                i = (flag & -flag).bit_length() - 1
                flag &= flag - 1
                A, S, _ = left[i]
                if all(m in P2 for m in S):
                    Y = [None] * k
                    for u, it in enumerate(B):
                        Y[h[u]] = it
                    if basis(A, Y, 0):
                        out.append((V, A, Y))
    return out


if __name__ == "__main__":
    expected = {
        (5, 3): {2: 18},
        (6, 3): {0: 63},
        (6, 5): {4: 20},
        (7, 3): {1: 918},
        (7, 5): {0: 55, 4: 42},
        (7, 7): {2: 5, 3: 8},
    }
    for k in range(3, 8):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if p > comb(k, k // 2):
                break
            counts = combined(k, p)
            assert dict(counts) == expected.get((k, p), {})
    print("All counts agree.")
