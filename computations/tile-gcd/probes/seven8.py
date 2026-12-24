"""Exact finite check for deletion of at most seven sizes, using integer arithmetic.
For each prime and each possible number of nonmultiples, project the nonmultiples
onto each axis. Record their interval order and endpoint residues. At the matching
stage index one axis by the tile subsets that could form a section perpendicular
to the other axis. All accepted pairs must pass equality and positivity checks.
"""

from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from math import comb


def axis(k, nz):
    for m in range(2, k + int(nz)):
        edges = [
            (a, b) for a, b in combinations(range(m + 1), 2) if not nz or b - a < m
        ]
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
            yield intervals, tuple(masks)


def null(M, p, n):
    rows = [[v % p for v in m] for m in M]
    j = 0
    fixed = {}
    for i in range(n):
        u = next((t for t in range(j, len(rows)) if rows[t][i]), None)
        if u is None:
            continue
        rows[u], rows[j] = rows[j], rows[u]
        w = pow(rows[j][i], -1, p)
        rows[j] = [(a * w) % p for a in rows[j]]
        for t in range(len(rows)):
            if t != j and rows[t][i]:
                rows[t] = [(a - rows[t][i] * b) % p for a, b in zip(rows[t], rows[j])]
        fixed[i] = j
        j += 1
    if any(row[-1] for row in rows[j:]):
        return
    free = [i for i in range(n) if i not in fixed]
    for z in product(range(p), repeat=len(free)):
        x = [0] * n
        for i, b in zip(free, z):
            x[i] = b
        for i, t in fixed.items():
            x[i] = (rows[t][-1] - sum(rows[t][i] * x[i] for i in free)) % p
        yield x


PRIMES=(2,3,5,7)
def sig(k, nz):
    P = list(axis(k, nz))
    print('axis',k,nz,len(P),flush=True)
    for p in PRIMES:
        # Modulo four the area of each odd square is 1 and every even square is 0.
        if p == 2 and k % 4 != nz:
            continue
        if p > comb(k, k // 2):
            continue
        C = defaultdict(list)
        for A, S in P:
            m = max(b for a, b in A)
            eq = []
            eq.append([1] + [0] * m + [0])
            eq.append([0] * m + [1, nz])
            for mask in S:
                line = [0] * (m + 1)
                for t, (a, b) in enumerate(A):
                    if mask >> t & 1:
                        line[a] -= 1
                        line[b] += 1
                eq.append(line + [nz])
            for x in null(eq, p, m + 1):
                v = tuple((x[b] - x[a]) % p for a, b in A)
                if min(v) == 0:
                    continue
                C[tuple(sorted(v))].append((A, S, v, tuple(x)))
        yield p, C


def basis(X, Y, nz):
    m = max(b for a, b in X)
    n = max(b for a, b in Y)
    eq = [
        [int(a <= i < b) for i in range(m)] + [-int(c <= i < d) for i in range(n)]
        for (a, b), (c, d) in zip(X, Y)
    ] + [[1] * m + [-1] * n] * nz
    proj = [row[:m] + [0] * n for row in eq[: len(X)]]
    pos = [[int(i == j) for i in range(m + n)] for j in range(m + n)]
    while eq:
        t = eq.pop()
        if not any(t):
            continue
        j = next(i for i, v in enumerate(t) if v)
        if t[j] < 0:
            t = [-v for v in t]

        def red(a):
            return [v * t[j] - a[j] * w for v, w in zip(a, t)]

        eq = [red(a) for a in eq]
        proj = [red(a) for a in proj]
        pos = [red(a) for a in pos]
        if len(set(map(tuple, proj))) < len(X):
            return False
    while pos:
        if any(max(a) <= 0 for a in pos):
            return False
        i = next(i for i, x in enumerate(pos[0]) if x)
        A = [a for a in pos if a[i] > 0]
        B = [a for a in pos if a[i] < 0]
        pos = [a for a in pos if not a[i]]
        for a in A:
            for b in B:
                pos.append([a[i] * y - b[i] * x for x, y in zip(a, b)])
    return True


def possible(T, R, nz):
    answer = []

    def grow(c, loc, mask):
        if loc == nz:
            answer.append(mask)
        for j, (a, b) in enumerate(T):
            if a >= c and R[a] == loc:
                grow(b, R[b], mask | 1 << j)

    grow(0, 0, 0)
    return answer


def match(k, nz, V, P):
    perms = [q for q in permutations(range(k)) if tuple(V[i] for i in q) == V]
    index = [0] * (1 << k)
    data = []
    for j, (T, S, v, R) in enumerate(P):
        ids = sorted(range(k), key=lambda i: v[i])
        A = tuple(T[i] for i in ids)
        M = tuple(sum(((s >> i) & 1) << t for t, i in enumerate(ids)) for s in S)
        F = possible(A, R, nz)
        for mask in F:
            index[mask] |= 1 << j
        data.append((A, M, F))
    matches = 0
    checks = 0
    tr = [
        tuple(
            sum(((mask >> i) & 1) << j for i, j in enumerate(q))
            for mask in range(1 << k)
        )
        for q in perms
    ]
    for j, (B, M, F) in enumerate(data):
        for h in tr:
            flag = (2 << j) - 1
            for s in M:
                flag &= index[h[s]]
                if flag == 0:
                    break
            if not flag:
                continue
            P2 = set(h[u] for u in F)
            while flag:
                i = (flag & -flag).bit_length() - 1
                flag &= flag - 1
                A, S, _ = data[i]
                checks += 1
                if all(m in P2 for m in S):
                    matches += 1
                    Y = [None] * k
                    for u, it in enumerate(B):
                        Y[h[1 << u].bit_length() - 1] = it
                    if basis(A, Y, nz):
                        SURV.append((k, nz, V, A, tuple(Y)))
    return matches, checks


SURV=[]
def control():
    # The eight odd tiles of a known 110 by 110 example must survive the pair
    # and geometry checks. Work with the given labeling to avoid computing 8! maps.
    pieces = [
        (60, 50, 23),
        (83, 50, 27),
        (60, 73, 7),
        (95, 77, 15),
        (54, 80, 13),
        (71, 89, 21),
        (92, 89, 3),
        (54, 93, 17),
    ]
    items = []
    for u in (0, 1):
        E = sorted({t[u] + d for t in pieces for d in (0, t[2])})
        A = tuple((E.index(t[u]), E.index(t[u] + t[2])) for t in pieces)
        S = {
            sum(1 << i for i, (a, b) in enumerate(A) if a <= j < b)
            for j in range(len(E) - 1)
        }
        items.append((A, S, set(possible(A, [x % 2 for x in E], 0))))
    X, Y = items
    assert X[1] <= Y[2] and Y[1] <= X[2] and basis(X[0], Y[0], 0)
    print("positive control: eight odd tiles passed", flush=True)



if __name__ == "__main__":
    import sys
    k=int(sys.argv[1]); PRIMES=tuple(int(a) for a in sys.argv[2].split(','))
    for nz in (0, 1):
        for p, C in sig(k, nz):
            total = Counter(); n0=len(SURV)
            for v, P in C.items():
                a, b = match(k, nz, v, P)
                total["raw"] += len(P); total["one-way"] += b; total["two-way"] += a
            print(k, nz, p, dict(total), 'survivors', len(SURV)-n0, flush=True)
            for s in SURV[n0:n0+40]: print('  S', p, s, flush=True)
