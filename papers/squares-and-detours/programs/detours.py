#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Numerical illustration and small structural tests for Section 3 of "Tiling a torus with few squares, and long detours in the minimum spanning tree".

Needs numpy and scipy. The theorems do not depend on this program.
"""
import random
import time
from collections import defaultdict

import numpy as np
from scipy.spatial import Delaunay, cKDTree


def delaunay_edges(X):
    s = Delaunay(X).simplices
    d = X.shape[1]
    E = np.concatenate([s[:, [i, j]] for i in range(d + 1) for j in range(i + 1, d + 1)])
    E.sort(axis=1)
    return np.unique(E, axis=0)


def spanning_tree(n, E, w):
    """Kruskal. Returns the mask of tree edges."""
    root = list(range(n))

    def find(x):
        while root[x] != x:
            root[x] = root[root[x]]
            x = root[x]
        return x

    mask = np.zeros(len(E), bool)
    for i in np.argsort(w):
        a, b = find(int(E[i, 0])), find(int(E[i, 1]))
        if a != b:
            root[a] = b
            mask[i] = True
    return mask


def tree_distances(n, tree, pairs):
    """Number of tree edges between the points of each pair, by binary lifting."""
    adj = [[] for _ in range(n)]
    for a, b in tree.tolist():
        adj[a].append(b)
        adj[b].append(a)
    depth = np.full(n, -1)
    parent = np.zeros(n, int)
    depth[0] = 0
    order = [0]
    for x in order:
        for y in adj[x]:
            if depth[y] < 0:
                depth[y] = depth[x] + 1
                parent[y] = x
                order.append(y)
    assert len(order) == n
    up = [parent]
    for _ in range(int(depth.max()).bit_length()):
        up.append(up[-1][up[-1]])
    a, b = pairs[:, 0].copy(), pairs[:, 1].copy()
    total = depth[a] + depth[b]
    swap = depth[a] < depth[b]
    a[swap], b[swap] = b[swap], a[swap]
    for k in range(len(up) - 1, -1, -1):
        move = depth[a] - (1 << k) >= depth[b]
        a[move] = up[k][a[move]]
    for k in range(len(up) - 1, -1, -1):
        move = (a != b) & (up[k][a] != up[k][b])
        a[move], b[move] = up[k][a[move]], up[k][b[move]]
    top = np.where(a == b, a, parent[a])
    return total - 2 * depth[top]


def largest(n, E, values):
    out = np.zeros(n, int)
    np.maximum.at(out, E[:, 0], values)
    np.maximum.at(out, E[:, 1], values)
    return out


def detour(near, X, x, y, length):
    """Least number of edges on a path from x to y with all edges shorter than length, or 0."""
    seen = {x}
    layer = [x]
    k = 0
    while layer:
        k += 1
        nxt = []
        for u in layer:
            for dist, v in near[u]:
                if dist >= length:
                    break
                if v not in seen:
                    if v == y:
                        return k
                    seen.add(v)
                    nxt.append(v)
        layer = nxt
    return 0


def neighbours(X, radius):
    tree = cKDTree(X)
    near = []
    for i, L in enumerate(tree.query_ball_point(X, radius)):
        row = [(float(np.hypot(*(X[i] - X[j]))), j) for j in L if j != i]
        row.sort()
        near.append(row)
    return near


def tail(values):
    return "  ".join(f"{m}:{np.mean(values >= m):.4f}" for m in (8, 16, 32, 64, 128, 256, 512, 1024) if np.any(values >= m))


def structure(seed):
    """All cycles of the graph of pairs at distance <= r reduce to polygons Z_e and triangles as in the proof of (c)."""
    rng = random.Random(seed)
    n = 60
    X = np.array([[rng.random() * n ** .5, rng.random() * n ** .5] for _ in range(n)])
    D = np.linalg.norm(X[:, None] - X[None], axis=2)
    r = rng.uniform(1.0, 2.2)
    near = [sorted((float(D[i, j]), j) for j in range(n) if j != i) for i in range(n)]
    adj = {i: [j for j in range(n) if j != i and D[i, j] <= r] for i in range(n)}
    steps = 0
    for _ in range(20):
        # a random closed walk as an integral chain
        x = rng.randrange(n)
        if not adj[x]:
            continue
        walk = [x]
        for _ in range(12):
            walk.append(rng.choice(adj[walk[-1]]))
        prev = {walk[-1]: None}
        queue = [walk[-1]]
        for u in queue:
            for v in adj[u]:
                if v not in prev:
                    prev[v] = u
                    queue.append(v)
        back = [x]
        while back[-1] != walk[-1]:
            back.append(prev[back[-1]])
        walk += back[::-1][1:]
        chain = defaultdict(int)

        def add(a, b, c):
            if a > b:
                a, b, c = b, a, -c
            chain[a, b] += c
            if not chain[a, b]:
                del chain[a, b]

        for a, b in zip(walk, walk[1:]):
            add(a, b, 1)
        while chain:
            (a, b), c = max(chain.items(), key=lambda t: D[t[0]])
            length = D[a, b]
            add(a, b, -c)
            mid = (X[a] + X[b]) / 2
            w = [i for i in range(n) if i not in (a, b) and np.linalg.norm(X[i] - mid) <= length / 2]
            if w:  # not a Gabriel edge: go around the triangle
                path = [a, w[0], b]
                # every point of the triangle is within length/2 of a vertex
                for _ in range(5):
                    u = np.random.default_rng(steps).dirichlet((1, 1, 1))
                    p = u @ X[[a, w[0], b]]
                    assert min(np.linalg.norm(p - X[i]) for i in path) <= length / 2 + 1e-9
            else:  # Gabriel edge: a path with shorter edges exists
                k = detour(near, X, a, b, length)
                assert k >= 2
                prev = {a: None}
                layer = [a]
                while b not in prev:
                    nxt = []
                    for u in layer:
                        for dist, v in near[u]:
                            if dist < length and v not in prev:
                                prev[v] = u
                                nxt.append(v)
                    layer = nxt
                path = [b]
                while path[-1] != a:
                    path.append(prev[path[-1]])
                path.reverse()
                assert len(path) == k + 1
            for u, v in zip(path, path[1:]):
                assert D[u, v] < length
                add(u, v, c)
            steps += 1
            assert not chain or max(D[t] for t in chain) < length
    return steps


def main():
    start = time.time()
    print("reductions of cycles in small examples:", sum(structure(s) for s in range(30)))
    rng = np.random.default_rng(4)
    for d, N in ((2, 100_000), (3, 20_000)):
        X = rng.random((N, d)) * N ** (1 / d)
        E = delaunay_edges(X)
        w = np.linalg.norm(X[E[:, 0]] - X[E[:, 1]], axis=1)
        T = spanning_tree(N, E, w)
        delta = largest(N, E, tree_distances(N, E[T], E))
        print(f"d={d} N={N} mean delta {delta.mean():.1f}  P(delta>=m)  {tail(delta)}")
    N = 20_000
    X = rng.random((N, 2)) * N ** .5
    E = delaunay_edges(X)
    w = np.hypot(*(X[E[:, 0]] - X[E[:, 1]]).T)  # the same formula as in neighbours, so that equal lengths compare as equal
    T = spanning_tree(N, E, w)
    dist = tree_distances(N, E[T], E)
    keep = w <= 5  # only a few edges at the border of the square are longer
    near = neighbours(X, 5)
    kap = np.ones(len(E), int)
    for i in np.nonzero(~T & keep)[0]:
        kap[i] = detour(near, X, int(E[i, 0]), int(E[i, 1]), w[i])
        assert 2 <= kap[i] <= dist[i]
    # tree edges have no path with shorter edges
    for i in np.nonzero(T)[0][:2000]:
        assert detour(near, X, int(E[i, 0]), int(E[i, 1]), w[i]) == 0
    kappa = largest(N, E, kap)
    print(f"d=2 N={N} mean kappa {kappa.mean():.2f} second moment {np.mean(kappa.astype(float) ** 2):.0f}  P(kappa>=m)  {tail(kappa)}")
    print("long Delaunay edges left out:", int((~keep).sum()), " seconds:", round(time.time() - start))


if __name__ == "__main__":
    main()
