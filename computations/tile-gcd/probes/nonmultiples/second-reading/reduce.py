"""Own implementation of the reduction (no code from skel.cc, check.py, realize.py).
Tiles [x,y,w,h,S]; S = nonmultiple square. Rules: (push) a line that touches no S-tile moves until a tile on one side
has height 0; (merge) two rectangles in parallel/series become one after permuting the blocks between them."""
from collections import defaultdict
def T(ts): return [[y,x,h,w,s] for x,y,w,h,s in ts]
def segs(ts,cross_breaks):
    """maximal horizontal segments (y,x0,x1). cross_breaks: split where a vertical line passes through"""
    at=defaultdict(list)
    for x,y,w,h,s in ts: at[y].append((x,x+w));at[y+h].append((x,x+w))
    out=[]
    for y,iv in at.items():
        iv.sort();cur=list(iv[0])
        for a,b in iv[1:]:
            br=False
            if a==cur[1] and cross_breaks:   # four corners meet at (a,y)?
                c=sum((x==a or x+w==a) and (y0==y or y0+h==y) for x,y0,w,h,s in ts); br=c==4
            if a>cur[1] or (a==cur[1] and br): out.append((y,*cur));cur=[a,b]
            else: cur[1]=max(cur[1],b)
        out.append((y,*cur))
    return out
def hsides(ts,cb):
    """for every horizontal segment: (tiles ending there from smaller y, tiles starting there)"""
    r=[]
    for y,a,b in segs(ts,cb):
        r.append(((y,a,b),[i for i,t in enumerate(ts) if t[1]+t[3]==y and a<=t[0] and t[0]+t[2]<=b],[i for i,t in enumerate(ts) if t[1]==y and a<=t[0] and t[0]+t[2]<=b]))
    return r
def push(ts,cb,shrink,m):
    H=max(t[1]+t[3] for t in ts);y0=min(t[1] for t in ts)
    for (y,a,b),lo,hi in hsides(ts,cb):
        if any(ts[i][4] for i in lo+hi): continue
        if (y in(y0,H)) and not shrink: raise AssertionError('board side without S although m does not divide it')
        side=lo if lo else hi
        d=min(ts[i][3] for i in side);assert d%m==0
        for i in lo: ts[i][3]-=d if side is lo else -d
        for i in hi:
            if side is lo: ts[i][1]-=d;ts[i][3]+=d
            else: ts[i][1]+=d;ts[i][3]-=d
        return [t for t in ts if t[3]>0]
    return None
def merge(ts,cb,shrink,m):
    """rectangles between the same two horizontal lines"""
    top={};bot={}
    for seg,lo,hi in hsides(ts,cb):
        for i in lo: bot[i]=seg
        for i in hi: top[i]=seg
    y0=min(t[1] for t in ts);H=max(t[1]+t[3] for t in ts);seen={}
    for i in sorted(range(len(ts)),key=lambda i:ts[i][0]):
        t=ts[i]
        if t[4]: continue
        k=(top[i],bot[i])
        if k in seen:
            r=ts[seen[k]];a=r[0]+r[2];w=t[2]
            for u in ts:
                if u is not t and a<=u[0]<t[0] and u[1]>=t[1] and u[1]+u[3]<=t[1]+t[3]: u[0]+=w
            r[2]+=w;return [u for u in ts if u is not t]
        seen[k]=i
        if t[1]==y0 and t[3]==H-y0 and shrink:      # parallel to the board
            for u in ts:
                if u[0]>t[0]: u[0]-=t[2]
            return [u for u in ts if u is not t]
    return None
def reduce(tiles,m,shrink):
    ts=[list(t) for t in tiles];S0=sorted(t[2] for t in ts if t[4])
    # horizontal lines pass through crossings; vertical ones are broken there
    while True:
        n=push(ts,False,shrink,m)
        if n is None: n=merge(ts,False,shrink,m)
        if n is None:
            u=T(ts);n=push(u,True,shrink,m)
            if n is None: n=merge(u,True,shrink,m)
            if n is None: break
            n=T(n)
        ts=n
        if not any(not t[4] for t in ts): break
    x0=min(t[0] for t in ts);y0=min(t[1] for t in ts)
    ts=[[x-x0,y-y0,w,h,s] for x,y,w,h,s in ts]
    W=max(t[0]+t[2] for t in ts);H=max(t[1]+t[3] for t in ts)
    assert sum(t[2]*t[3] for t in ts)==W*H and sorted(t[2] for t in ts if t[4])==S0
    for i,a in enumerate(ts):
        assert a[4] and a[2]==a[3] and a[2]%m or not a[4] and a[2]%m==0==a[3]%m
        for b in ts[:i]: assert a[0]+a[2]<=b[0] or b[0]+b[2]<=a[0] or a[1]+a[3]<=b[1] or b[1]+b[3]<=a[1]
    return ts,W,H
def graph(ts,W,H,m,shrink):
    """plane graph with rotation: vertices horizontal lines; returns adj (cyclic lists of (vertex, label)), heights.
    label: 'S','Z' or 'B' (board); in case A the board is a Z"""
    hs=hsides(ts,False);vi={s:i for i,(s,_,_) in enumerate(hs)}
    top={};bot={}
    for s,lo,hi in hs:
        for i in lo: bot[i]=vi[s]
        for i in hi: top[i]=vi[s]
    adj=[]
    for s,lo,hi in hs:
        L=[(bot[i],i) for i in sorted(hi,key=lambda i:ts[i][0])];U=[(top[i],i) for i in sorted(lo,key=lambda i:-ts[i][0])]
        adj.append(L+U)           # one sense of rotation
    a=next(i for i,(s,lo,hi) in enumerate(hs) if not lo);b=next(i for i,(s,lo,hi) in enumerate(hs) if not hi)
    adj[a].append((b,-1));adj[b].append((a,-1))
    lab=lambda i:('Z' if shrink else 'B') if i<0 else 'S' if ts[i][4] else 'Z'
    return [[(v,lab(i)) for v,i in r] for r in adj],[s[0] for s,_,_ in hs]
def code(adj,y,m):
    """canonical form under isomorphism, reflection, y -> u*y+c"""
    from math import gcd
    un=[u for u in range(1,m) if gcd(u,m)==1] or [1];best=None
    for ref in(1,-1):
        A=[r[::ref] for r in adj]
        for a in range(len(A)):
            for s in range(len(A[a])):
                num={a:0};order=[(a,s)];out=[];q=0
                while q<len(order):
                    v,st=order[q];q+=1;r=A[v]
                    for j in range(len(r)):
                        w,l=r[(st+j)%len(r)]
                        if w not in num:
                            num[w]=len(num);order.append((w,next(i for i,(z,_) in enumerate(A[w]) if z==v)))
                        out.append((num[w],l))
                    out.append((-1,''))
                base=[(y[v]-y[a])%m for v,_ in order]
                for u in un:
                    c=(tuple(out),tuple(u*z%m for z in base))
                    if best is None or c<best: best=c
    return best
def stats(ts,W,H,m,shrink):
    """bound of the lemma, number of S-ends (board counted if not shrink) of every line, simplicity, minimum degree"""
    k=sum(t[4] for t in ts);E=len(ts)+1;low=99
    for A,cb in((ts,False),(T(ts),True)):
        hh=max(t[1]+t[3] for t in A)
        for (y,_,_),lo,hi in hsides(A,cb): low=min(low,sum(A[i][4] for i in lo+hi)+(y in(0,hh) and not shrink))
    adj,y=graph(ts,W,H,m,shrink)
    simple=all(len({v for v,_ in r})==len(r) for r in adj);md=min(len(r) for r in adj)
    assert all(sum((y[v]-y[w])*(-1 if l=='B' else 1) for w,l in r)%m==0 for v,r in enumerate(adj))
    return k,E,(2*k-2 if shrink else 2*k),low,simple,md
