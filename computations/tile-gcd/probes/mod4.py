"""Can the 8 odd tiles of an even primitive square leave all other sides divisible by 4?
For every k=8, p=2, even-board configuration surviving seven.py's tests, try to lift the
endpoint residues to Z/4 with odd tile residues, section sums = board mod 4 and chain rules."""
import sys, itertools, importlib.util
from collections import Counter
spec = importlib.util.spec_from_file_location("s8", sys.argv[1]); s8 = importlib.util.module_from_spec(spec); spec.loader.exec_module(s8)
s8.PRIMES = (2,)
k = 8
MOD = int(sys.argv[2]) if len(sys.argv) > 2 else 4
for p, C in s8.sig(k, 0):
    for v, P in C.items():
        s8.match(k, 0, v, P)
surv = s8.SURV
print("p=2 survivors", len(surv), flush=True)

def axis_solutions(T, U, rho):
    """T: intervals on this axis, U: intervals on the other axis. Residues on this axis' ranks."""
    m = max(b for a, b in T); n = max(b for a, b in U)
    par = list(range(m + 3)); Z, R = m + 1, m + 2
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    def union(a, b):
        par[find(a)] = find(b)
    for j in range(n):  # sections perpendicular: tiles active in other-axis gap j, chained along this axis
        act = sorted((T[i] for i, (c, d) in enumerate(U) if c <= j < d))
        if not act:
            continue  # allowed only if rho == 0; handled by sums on the other axis
        union(act[0][0], Z)
        for (a, b), (c, d) in zip(act, act[1:]):
            if b > c: return set()
            union(b, c)
        union(act[-1][1], R)
    if rho == 0: union(Z, R)
    elif find(Z) == find(R): return set()
    reps = sorted({find(i) for i in range(m + 1)} - {find(Z), find(R)})
    out = set()
    for vals in itertools.product(range(MOD), repeat=len(reps)):
        val = {find(Z): 0, find(R): rho}
        val.update(zip(reps, vals))
        x = [val[find(i)] for i in range(m + 1)]
        sig = tuple((x[b] - x[a]) % MOD for a, b in T)
        if any(s % 2 == 0 for s in sig): continue
        ok = True
        for j in range(m):
            tot = sum(s for s, (a, b) in zip(sig, T) if a <= j < b)
            if tot % MOD != rho: ok = False; break
        if ok: out.add(sig)
    return out

res = Counter()
for (kk, nz, V, A, Y) in surv:
    for rho in range(0, MOD, 2):
        sx = axis_solutions(A, Y, rho)
        if not sx: continue
        sy = axis_solutions(Y, A, rho)
        if sx & sy:
            res[rho] += 1
            if res[rho] <= 3: print("LIFT", rho, A, Y, sorted(sx & sy)[:2], flush=True)
print("mod", MOD, "lifts by board residue:", dict(res), "of", len(surv))
