"""Exact tests of the candidates printed by skel. args: m [maxk] ; stdin candidates ; prints the good ones.
lift: the residues lift to an integer solution of dx=dy on all nonmultiples (dx=-dy on the board, case B).
bracket (case B): conductance with rectangles deleted < 1 < conductance with rectangles contracted => W=H solvable with positive sizes."""
import sys, math, random
from fractions import Fraction as Fr
from collections import Counter
from intsolve import int_solvable
def parse(l):
    h,y,a=l.strip().split('|'); t,k,e=h.split(); y=list(map(int,y.split())); adj=[list(map(int,s.split(','))) for s in a.split()]
    y=y[:len(adj)]
    E=[(i,j) for i in range(len(adj)) for j in adj[i] if j>i]   # same order as skel.cc
    face={};nf=0
    for a0 in range(len(adj)):
        for b0 in adj[a0]:
            if (a0,b0) in face: continue
            a,b=a0,b0
            while (a,b) not in face:
                face[a,b]=nf; i=adj[b].index(a); a,b=b,adj[b][(i+1)%len(adj[b])]
            nf+=1
    return t,int(k),int(e),y,adj,E,face,nf
def system(m,t,e,y,E,face,nf):
    """rows over (heights, faces) for the nonmultiples; residue vector"""
    n=len(y); R=[]
    for i,(u,v) in enumerate(E):
        if (y[u]-y[v])%m==0: continue
        r=[0]*(n+nf); r[v]+=1; r[u]-=1; s=1 if i==e else -1
        r[n+face[v,u]]+=s; r[n+face[u,v]]-=s; R.append(r)     # (y_v-y_u) = (x_right - x_left), sign -1 on the board
    # residues of faces: every edge, rectangles have dx=0
    x=[None]*nf; x[0]=0; ch=True
    while ch:
        ch=False
        for i,(u,v) in enumerate(E):
            d=(y[v]-y[u])%m
            if i==e: d=-d
            a,b=face[v,u],face[u,v]       # x[a]-x[b]=d
            if x[b] is not None and x[a] is None: x[a]=(x[b]+d)%m; ch=True
            if x[a] is not None and x[b] is None: x[b]=(x[a]-d)%m; ch=True
            if x[a] is not None and x[b] is not None: assert (x[a]-x[b]-d)%m==0
    return R,y+x
def lift(m,R,r):
    rr=[sum(a*b for a,b in zip(row,r)) for row in R]; assert all(z%m==0 for z in rr)
    return int_solvable(R,[-z//m for z in rr])
def cond(n,edges,s,t):
    """effective conductance, float"""
    par=list(range(n))
    def f(a):
        while par[a]!=a: a=par[a]
        return a
    for a,b in edges: par[f(a)]=f(b)
    if f(s)!=f(t): return 0.0
    V=[v for v in range(n) if f(v)==f(s) and v!=t]; ix={v:i for i,v in enumerate(V)}; N=len(V)
    A=[[Fr(0)]*(N+1) for _ in V]
    for a,b in edges:
        if a==b or f(a)!=f(s): continue
        for p,q in((a,b),(b,a)):
            if p!=t:
                A[ix[p]][ix[p]]+=1
                if q!=t: A[ix[p]][ix[q]]-=1
    A[ix[s]][N]=Fr(1)
    for i in range(N):
        k=next(k for k in range(i,N) if A[k][i]); A[i],A[k]=A[k],A[i]
        for k in range(N):
            if k!=i and A[k][i]:
                g=A[k][i]/A[i][i]; A[k]=[p-g*q for p,q in zip(A[k],A[i])]
    return 1/(A[ix[s]][N]/A[ix[s]][ix[s]])
def bracket(m,e,y,E):
    n=len(y); S=[E[i] for i in range(len(E)) if i!=e and (y[E[i][0]]-y[E[i][1]])%m]; Z=[E[i] for i in range(len(E)) if i!=e and (y[E[i][0]]-y[E[i][1]])%m==0]
    s,t=E[e]; lo=cond(n,S,s,t); par=list(range(n))
    def f(a):
        while par[a]!=a: a=par[a]
        return a
    for a,b in Z: par[f(a)]=f(b)
    if f(s)==f(t): return lo,float('inf')
    return lo,cond(n,[(f(a),f(b)) for a,b in S],f(s),f(t))
def realsol(n,E,e,c):
    """heights for conductances c, board edge e=(s,t): y[s]=0,y[t]=1"""
    s,t=E[e]; V=[v for v in range(n) if v not in(s,t)]; ix={v:i for i,v in enumerate(V)}; N=len(V)
    A=[[0.0]*(N+1) for _ in V]
    for i,(u,v) in enumerate(E):
        if i==e: continue
        for p,q in((u,v),(v,u)):
            if p in ix:
                A[ix[p]][ix[p]]+=c[i]
                if q in ix: A[ix[p]][ix[q]]-=c[i]
                elif q==t: A[ix[p]][N]+=c[i]
    for i in range(N):
        k=max(range(i,N),key=lambda k:abs(A[k][i])); A[i],A[k]=A[k],A[i]
        for k in range(N):
            if k!=i:
                g=A[k][i]/A[i][i]
                if g: A[k]=[a-g*b for a,b in zip(A[k],A[i])]
    y=[0.0]*n; y[t]=1.0
    for v in V: y[v]=A[ix[v]][N]/A[ix[v]][ix[v]]
    C=sum(c[i]*abs(y[u]-y[v]) for i,(u,v) in enumerate(E) if i!=e and s in(u,v))
    return y,C
def positive(m,t,e0,y,E):
    """boards e for which random positive conductances of the rectangles give different nonzero sizes (floats, a screening test).
    Generic distinctness on the linear space is not enough: a balanced bridge has size 0 for all positive conductances."""
    Z=[i for i in range(len(E)) if i!=e0 and (y[E[i][0]]-y[E[i][1]])%m==0]; good=[]; rng=random.Random(1)
    for e in ([e0] if t=='B' else Z):
        ZZ=[i for i in Z if i!=e]
        for _ in range(4):
            c=[1.0]*len(E)
            for i in ZZ: c[i]=math.exp(rng.gauss(0,1))
            f=lambda q:realsol(len(y),E,e,[c[i]*(q if i in ZZ else 1) for i in range(len(E))])
            try:
                lo=hi=1.0
                if t=='B':
                    lo,hi=1e-5,1e5
                    if f(lo)[1]>1 or f(hi)[1]<1: continue
                    for _ in range(60):
                        md=math.sqrt(lo*hi)
                        if f(md)[1]<1: lo=md
                        else: hi=md
                z,_=f(lo)
            except ZeroDivisionError: continue
            d=[abs(z[u]-z[v]) for u,v in E]; s=sorted(d[i] for i in range(len(E)) if i!=e and i not in ZZ)
            if min(d)>1e-9 and all(q-p>1e-9 for p,q in zip(s,s[1:])): good.append(e); break
    return good
if __name__=='__main__':
    m=int(sys.argv[1]); mk=int(sys.argv[2]) if len(sys.argv)>2 else 99; st=Counter()
    for l in sys.stdin:
        t,k,e,y,adj,E,face,nf=parse(l)
        if k>mk: continue
        assert len(adj)-len(E)+nf==2
        if math.gcd(m,*[y[u]-y[v] for u,v in E])>1: continue      # all sides share a factor with m: not primitive
        st[t,k,'in']+=1
        R,r=system(m,t,e,y,E,face,nf)
        if not lift(m,R,r): continue
        st[t,k,'lift']+=1
        if t=='B':
            lo,hi=bracket(m,e,y,E)
            if not lo<1<hi: continue
            st[t,k,'bracket']+=1
        pos=positive(m,t,e,y,E)
        if not pos: continue
        st[t,k,'real']+=1
        print(l.strip())
    for k in sorted(st): print(k,st[k],file=sys.stderr)
