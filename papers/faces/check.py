"""Compare chain triangulations, half-open boxes and the Ehrhart formula."""
from itertools import combinations, permutations, product
from math import comb


def ordered(n, m):
    faces = [set() for _ in range(n+1)]
    for base in product(range(m), repeat=n):
        for order in permutations(range(n)):
            chain = [base]
            for i in order:
                p = list(chain[-1])
                p[i] += 1
                if p != sorted(p):
                    break
                chain.append(tuple(p))
            if len(chain) == n+1 and tuple(sorted(base)) == base:
                for k, collection in enumerate(faces):
                    collection.update(combinations(chain, k+1))
    return list(map(len, faces))


def boxes(n, m):
    # Every coefficient is h/m, including at vertex 0 by integral height.
    # Zero coefficient selects a smaller face, so enumerate all faces at once.
    counts = [0]*(n+1)
    for h in product(range(m+1), repeat=n+1):
        j, rem = divmod(sum(h), m)
        if rem or j == 0:
            continue
        s = len(h)-h.count(0)
        for i in range(s-j+1):
            counts[j+i-1] += comb(s-j, i)
    return counts


for n, m_max in enumerate([0, 10, 7, 5, 4, 3]):
    for m in range(1, m_max+1):
        formula = [sum((-1)**(k+1-r)*comb(k, r-1)*comb(m*r+n, n)
                       for r in range(1, k+2)) for k in range(n+1)]
        assert ordered(n, m) == boxes(n, m) == formula
    if n:
        print(n, m_max, formula)
