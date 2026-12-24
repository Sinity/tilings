"""Number of rooted simple 2-connected plane graphs of minimum degree 3 with v vertices and e edges, without plantri:
Brown-Tutte's formula for non-separable maps -> 3-connected maps -> networks without series or parallel pairs of single edges.
Series in z (edges) with polynomial coefficients in x (inner vertices)."""
from math import factorial as f
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 24
def zero(): return [{} for _ in range(N+1)]
def add(*A):
    r=zero()
    for s,a in A:
        for i in range(N+1):
            for k,c in a[i].items(): r[i][k]=r[i].get(k,0)+s*c
    return r
def mul(a,b,sh=0):
    r=zero()
    for i in range(N+1):
        if a[i]:
            for j in range(N+1-i):
                for k,c in a[i].items():
                    for l,d in b[j].items(): r[i+j][k+l+sh]=r[i+j].get(k+l+sh,0)+c*d
    return r
def eq(a,b): return all({k:c for k,c in x.items() if c}=={k:c for k,c in y.items() if c} for x,y in zip(a,b))
def fix(F):                     # solution of X = F(X), correct up to z^N
    X=zero()
    while True:
        Y=F(X)
        if eq(X,Y): return X
        X=Y
z=zero(); z[1]={0:1}
# all networks: non-separable maps with i+1 vertices, j+1 faces, i+j edges, root edge removed
D=zero()
for i in range(1,N+1):
    for j in range(1,N+2-i):
        D[i+j-1][i-1]=f(2*i+j-2)*f(2*j+i-2)//(f(i)*f(j)*f(2*i-1)*f(2*j-1))
S=fix(lambda S:mul(add((1,D),(-1,S)),D,1)); P=fix(lambda P:mul(add((1,D),(-1,P)),D))
H=add((1,D),(-1,z),(-1,S),(-1,P))
T=zero(); rest=H; pw=[None,D]
for q in range(2,N+1): pw.append(mul(pw[-1],D))
for q in range(1,N+1):         # T[q][k]: 3-connected maps with q+1 edges, k+2 vertices
    T[q]={k:c for k,c in rest[q].items() if c}
    if T[q]:
        t=zero(); t[0]=T[q]; rest=add((1,rest),(-1,mul(t,pw[q])))
def core(X):
    r=zero(); p=X
    for q in range(1,N+1):
        if q>1: p=mul(p,X)
        if T[q]: t=zero(); t[0]=T[q]; r=add((1,r),(1,mul(t,p)))
    return r
# networks with no two single edges next to each other in series and at most one single edge in parallel
S=zero();P=zero();H=zero()
one=zero(); one[0]={0:1}
def seq(first,step,sh):         # nonempty sequences: first, first*step, ...
    r=zero(); t=first
    while any(t): r=add((1,r),(1,t)); t=mul(t,step,sh); t=[{k:c for k,c in a.items() if c} for a in t]
    return r
while True:
    G=add((1,P),(1,H))
    # series: words in G and z of length >= 2, no zz
    A=zero();B=zero()          # words ending in G / in z
    while True:
        A2=add((1,G),(1,mul(add((1,A),(1,B)),G,1))); B2=add((1,z),(1,mul(A,z,1)))
        if eq(A,A2) and eq(B,B2): break
        A,B=A2,B2
    S2=add((1,A),(1,B),(-1,G),(-1,z))
    U=add((1,S),(1,H)); s=seq(U,U,0); s1=add((1,one),(1,s))
    P2=add((1,s),(-1,U),(1,mul(mul(s1,z),s1)),(-1,z))
    H2=core(add((1,z),(1,S),(1,P),(1,H)))
    if eq(S,S2) and eq(P,P2) and eq(H,H2): break
    S,P,H=S2,P2,H2
# root edge + network: S must not begin or end with a single edge, P must not contain one
G=add((1,P),(1,H)); M=G; R=add((1,G))
W=zero()                        # words beginning with G: ending in G (a), in z (b)
a=G;b=zero()
while True:
    a2=add((1,G),(1,mul(add((1,a),(1,b)),G,1))); b2=mul(a,z,1)
    if eq(a,a2) and eq(b,b2): break
    a,b=a2,b2
U=add((1,S),(1,H)); s=seq(U,U,0)
total=add((1,H),(1,a),(-1,G),(1,s),(-1,U))
for e in range(6,N+1):
    for k,c in sorted(total[e-1].items()):
        if c: print("v",k+2,"e",e,"rooted",c)
