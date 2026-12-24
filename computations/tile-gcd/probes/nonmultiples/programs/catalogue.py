"""Simple perfect rectangles from planar_code of polyhedral graphs (plantri) on stdin -> pickle of (W,H,[(x,y,s)..]). exact."""
import sys,pickle
from math import gcd
def read(f):
    assert f.read(15)==b'>>planar_code<<'
    d=f.read(); i=0
    while i<len(d):
        n=d[i]; i+=1; adj=[]
        for _ in range(n):
            r=[]
            while d[i]: r.append(d[i]-1); i+=1
            i+=1; adj.append(r)
        yield adj
def faces(adj):
    face={};nf=0
    for a0 in range(len(adj)):
        for b0 in adj[a0]:
            if (a0,b0) in face: continue
            a,b=a0,b0
            while (a,b) not in face:
                face[a,b]=nf; i=adj[b].index(a); a,b=b,adj[b][(i+1)%len(adj[b])]
            nf+=1
    return face,nf
def bareiss_solve(A,b):
    """solve A z = b over Q, integers: returns (numerators, det)"""
    n=len(A); M=[r[:]+[c] for r,c in zip(A,b)]; prev=1
    for k in range(n):
        p=next((i for i in range(k,n) if M[i][k]),None)
        if p is None: return None
        if p!=k: M[k],M[p]=M[p],M[k]
        for i in range(n):
            if i!=k:
                M[i]=[(M[k][k]*M[i][j]-M[i][k]*M[k][j])//prev for j in range(n+1)]
        prev=M[k][k]
    return [M[i][n] for i in range(n)],prev
def main(out):
    cat={}
    for adj in read(sys.stdin.buffer):
        n=len(adj); face,nf=faces(adj); E=[(u,v) for u in range(n) for v in adj[u] if v>u]
        for s,t in E:
            # y[s]=0 ; unit current in at s, out at t in the graph without st
            V=[v for v in range(n) if v!=s]; ix={v:i for i,v in enumerate(V)}
            A=[[0]*(n-1) for _ in V]
            for u,v in E:
                if (u,v)==(s,t): continue
                for p,q in((u,v),(v,u)):
                    if p!=s:
                        A[ix[p]][ix[p]]+=1
                        if q!=s: A[ix[p]][ix[q]]-=1
            z=bareiss_solve(A,[1 if v==t else 0 for v in V])
            if z is None: continue
            y=[0]*n
            for v in V: y[v]=z[0][ix[v]]
            W=z[1]
            if W<0: y=[-c for c in y]; W=-W
            sd=[abs(y[u]-y[v]) for u,v in E if (u,v)!=(s,t)]
            if 0 in sd or len(set(sd))<len(sd): continue
            g=gcd(*sd); y=[c//g for c in y]; W//=g
            # x: right face - left face = dy
            x={face[t,s]:0}; todo=[face[t,s]]; 
            nb={}
            for u,v in E:
                if (u,v)==(s,t): continue
                a,b=face[v,u],face[u,v]; d=y[v]-y[u]     # x[a]-x[b]=d
                nb.setdefault(b,[]).append((a,d)); nb.setdefault(a,[]).append((b,-d))
            while todo:
                f=todo.pop()
                for a,d in nb.get(f,[]):
                    if a not in x: x[a]=x[f]+d; todo.append(a)
            T=[]
            for u,v in E:
                if (u,v)==(s,t): continue
                if y[u]>y[v]: u,v=v,u
                a,b=face[v,u],face[u,v]; lo=min(x[a],x[b]); assert abs(x[a]-x[b])==y[v]-y[u]
                T.append((lo,y[u],y[v]-y[u]))
            mx=min(p for p,_,_ in T); T=sorted((p-mx,q,r) for p,q,r in T)
            H=y[t]; assert sum(r*r for _,_,r in T)==W*H and max(p+r for p,_,r in T)==W
            key=(W,H,tuple(sorted(r for _,_,r in T)))
            if key not in cat: cat[key]=(W,H,T)
    L=list(cat.values()); pickle.dump(L,open(out,'wb'))
    from collections import Counter
    print(sorted(Counter(len(t) for _,_,t in L).items()))
if __name__=='__main__': main(sys.argv[1])
