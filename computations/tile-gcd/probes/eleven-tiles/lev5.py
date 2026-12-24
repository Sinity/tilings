"""Search for level graphs with few edges, for an unknown odd prime, in exact integers.
One axis, all primes p >= 5 at once. Not used by Lean.
Usage: python3 lev5.py K R 2   (K nonmultiples, R=0 if p divides both sides of the board, R=1 for a square with side not divisible by p)."""
import sys
from fractions import Fraction
sys.setrecursionlimit(10000)
# search with unknown odd p: rows over Z, modulus state: ('?',excluded primes) or q
K=int(sys.argv[1]); BAT=int(sys.argv[2]); PR=int(sys.argv[3])
W=K+BAT
cnt={'node':0,'leaf':0,'cls':0,'maxabs':0,'bad':0}
def pf(d):
    d=abs(d);s=set();q=2
    while d>1:
        while d%q==0: s.add(q); d//=q
        q+=1
    return s
def reduce(rows,x,q):
    for j,r in rows:
        if x[j] and (q is None or x[j]%q):
            a,b=r[j],x[j]; x=[a*u-b*w for u,w in zip(x,r)]
    if q: x=[u%q for u in x]
    for u in x: cnt['maxabs']=max(cnt['maxabs'],abs(u))
    return x
def addrow(rows,ex,q,x,c):
    """yield list of (rows,ex,q) after adding eq x=0 ; c = number classes"""
    x=reduce(rows,x,q)
    if not any(x): yield rows,ex,q; return
    if q is None:
        # choose pivot with fewest unexcluded primes
        best=min((i for i in range(len(x)) if x[i]), key=lambda i:(len(pf(x[i])-ex),abs(x[i])))
        new=pf(x[best])-ex
        for qq in new:
            # restart rows mod qq
            yield from readd([r for j,r in rows]+[x],qq)
        yield rows+[(best,x)],ex|new,None
    else:
        j=next(i for i in range(len(x)) if x[i]); yield rows+[(j,x)],ex,q
def readd(L,q):
    rows=[]
    for x in L:
        x=reduce(rows,x,q)
        if any(x):
            j=next(i for i in range(len(x)) if x[i]); rows=rows+[(j,x)]
    yield rows,frozenset(),q
NC=W+1
def consistent(rows,q,c):
    for a in range(c):
        for b in range(a):
            x=[0]*NC; x[a]=1;x[b]=-1
            if not any(reduce(rows,x,q)): return False
    return True
def realcheck(E,cls,c):
    n=len(cls); R=[[0]*n for _ in range(c)]
    for i,(a,b) in enumerate(E):
        w=-1 if BAT and i==0 else 1
        A,B=cls[a],cls[b]
        R[A][a]+=w;R[A][b]-=w;R[B][b]+=w;R[B][a]-=w
    rows=[]
    for x in R:
        x=reduce(rows,x,None)
        if any(x):
            j=min((i for i in range(n) if x[i]),key=lambda i:abs(x[i])); rows.append((j,x))
    def z(v): return not any(reduce(rows,v,None))
    for a in range(n):
        for b in range(a):
            x=[0]*n;x[a]=1;x[b]=-1
            if z(x): return True
    for i,(a,b) in enumerate(E):
        for (d,e) in E[:i]:
            for s in (1,-1):
                x=[0]*n;x[a]+=1;x[b]-=1;x[d]-=s;x[e]+=s
                if z(x): return True
    return False
def need(E,cls,c,v,strong):
    n=len(cls);deg=[0]*n
    for a,b in E: deg[a]+=1;deg[b]+=1
    if strong: 
        t=0
        for X in range(c): t+=max(3,sum(max(2,deg[u]) for u in range(n) if cls[u]==X))
    else: t=sum(max(2,d) for d in deg)
    return t<=2*W
def law(E,cls,v):
    x=[0]*NC
    for i,(a,b) in enumerate(E):
        w=-1 if BAT and i==0 else 1
        if a==v: x[cls[b]]+=w;x[cls[a]]-=w
        if b==v: x[cls[a]]+=w;x[cls[b]]-=w
    return x
def go(v,u,E,cls,c,st):
    # process vertex v; decide adjacency with known u>v ; u==len -> new ones
    cnt['node']+=1
    if len(E)>W: return
    if PR and not need(E,cls,c,v,PR>1): return
    n=len(cls)
    if v==n:
        cnt['leaf']+=1
        if not realcheck(E,cls,c): cnt['bad']+=1; print("BAD",E,cls,st)
        # another component
        for x in range(c+1): 
            go(v,v+1,E,cls+[x],max(c,x+1),st)
        return
    if u<n:
        go(v,u+1,E,cls,c,st)
        if cls[u]!=cls[v] and (v,u) not in E: go(v,u+1,E+[(v,u)],cls,c,st)
        return
    # close
    if not any(v in e for e in E): 
        if len(E)<W:
            for x in range(c+1):
                if x!=cls[v]: go(v,n+1,E+[(v,n)],cls+[x],max(c,x+1),st)
        return
    for s in addrow(*st,law(E,cls,v),c):
        if consistent(s[0],s[2],c): go(v+1,v+2,E,cls,c,s)
    if len(E)<W:
        for x in range(c+1):
            if x!=cls[v]: go(v,n+1,E+[(v,n)],cls+[x],max(c,x+1),st)
st=([],frozenset([2,3]),None)
if BAT: go(0,2,[(0,1)],[0,1],2,st)
else: go(0,1,[],[0],1,st)
print(K,BAT,PR,cnt)
