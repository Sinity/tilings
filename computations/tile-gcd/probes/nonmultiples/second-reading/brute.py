"""Own exhaustive version of skel.cc for small graphs: python3 brute.py M KA KB EDGES < planar_code ; stdin2 = skel output file as last argument.
All residue vectors by backtracking (no linear algebra); distinctness exactly, over the rationals."""
import sys
from fractions import Fraction as Fr
from math import gcd
def main():
    m,KA,KB=map(int,sys.argv[1:4]);d=sys.stdin.buffer.read();i=15;mine=set();ng=0
    while i<len(d):
        if d[i:i+2]==b'>>': i+=15;continue
        n=d[i];i+=1;adj=[]
        for _ in range(n):
            r=[]
            while d[i]: r.append(d[i]-1);i+=1
            i+=1;adj.append(tuple(r))
        ng+=1;E=[(u,v) for u in range(n) for v in adj[u] if v>u]
        face={};nf=0
        for a in range(n):
            for b in adj[a]:
                if (a,b) in face: continue
                p=(a,b)
                while p not in face:
                    face[p]=nf;u,v=p;r=adj[v];p=(v,r[(r.index(u)+1)%len(r)])
                nf+=1
        last=[max((v,)+adj[v]) for v in range(n)]
        for e in [-1]+list(range(len(E))):
            if (e<0 and KA<0) or (e>=0 and KB<0): continue
            wt=lambda u,v:-1 if e>=0 and {u,v}==set(E[e]) else 1
            y=[0]*n
            def rec(v):
                if v==n:
                    if e>=0 and y[E[e][0]]==y[E[e][1]]: return
                    k=sum(y[a]!=y[b] for a,b in E)
                    if e<0 and k in(0,len(E)): return
                    if e>=0:k-=1
                    if k>(KA if e<0 else KB): return
                    if not distinct(n,nf,E,face,y,e): return
                    c=min(tuple((u*(z-y[-1]))%m for z in y) for u in range(1,m) if gcd(u,m)==1)
                    mine.add(('A' if e<0 else 'B',k,e,c,adj_t));return
                for a in range(m):
                    y[v]=a
                    if all(sum(wt(u,w)*(y[u]-y[w]) for w in adj[u])%m==0 for u in range(v+1) if last[u]==v): rec(v+1)
                    if v==0: break
            adj_t=tuple(adj);rec(0)
    theirs=set()
    for l in open(sys.argv[4]):
        h,y,a=l.strip().split('|');t,k,e=h.split();ad=tuple(tuple(map(int,s.split(','))) for s in a.split());y=list(map(int,y.split()))[:len(ad)]
        if int(k)>(KA if t=='A' else KB): continue
        c=min(tuple((u*(z-y[-1]))%m for z in y) for u in range(1,m) if gcd(u,m)==1);theirs.add((t,int(k),int(e),c,ad))
    print('m',m,'graphs',ng,'mine',len(mine),'skel',len(theirs),'EQUAL' if mine==theirs else 'DIFFERENT',list(mine^theirs)[:2])
def distinct(n,nf,E,face,y,e):
    B={}                                      # row space, reduced on the fly
    def red(v):
        v={a:b for a,b in v.items() if b}
        while v:
            p=min(v)
            if p not in B: return v
            c=v[p]
            for a,b in B[p].items():
                v[a]=v.get(a,0)-c*b
                if not v[a]: del v[a]
        return v
    def form(i,kind):
        u,v=E[i];r={}
        if kind=='y': r[v]=Fr(1);r[u]=Fr(-1)
        else: r[n+face[v,u]]=Fr(1);r[n+face[u,v]]=r.get(n+face[u,v],0)-Fr(1)
        return r
    def comb(a,b,s):
        r=dict(a)
        for k,v in b.items(): r[k]=r.get(k,0)+s*v
        return r
    S=[i for i,(u,v) in enumerate(E) if y[u]!=y[v]]
    for i in S:
        r=red(comb(form(i,'y'),form(i,'x'),1 if i==e else -1))
        if r:
            p=min(r);c=r[p];B[p]={a:b/c for a,b in r.items()}
    if any(not red(form(i,'y')) for i in range(len(E))): return False
    if any(not red(form(i,'x')) for i in range(len(E)) if i not in S): return False
    T=[i for i in S if i!=e]
    return all(red(comb(form(i,'y'),form(j,'y'),s)) for a,i in enumerate(T) for j in T[:a] for s in(1,-1))
main()
