"""p = 5, square of side n not divisible by 5, eleven nonmultiples: corner law at every height.
y-axis: an eleven-tile survivor of lev5.py 11 1 2 whose residues lift (lift1.py).  x only modulo 5.
Coordinates are scaled by a unit so that n = 1 mod 5; the board is a tile of weight -1 from x class 0 to 1.
At every height the corners cancel (corner law, Lemma 4.4, at one height).  The x class multigraph must be that of a lifting survivor too
(or its mirror image x -> 1-x).  Usage: semi11.py FROM TO [nolift]
With a third argument the lift test is not used: all eleven-tile survivors with p = 5, all their residues."""
import sys, itertools, pickle
from collections import Counter
from ana import load, residues, classlaws
from intsolve import int_solvable
P=5
NOLIFT=len(sys.argv)>3   # third argument: do not use the lift test at all
PAIRS=[(a,b) for a in range(P) for b in range(a+1,P)]; PI={e:i for i,e in enumerate(PAIRS)}
def lifts(E,cls,rho):
    R=classlaws(E,cls,1); rv=[rho[cls[v]] for v in range(len(cls))]
    Rr=[sum(a*b for a,b in zip(row,rv)) for row in R]
    return int_solvable(R,[-z//P for z in Rr])
G=[]
for E,cls,q,_ in load('L111'):
    if len(E)-1!=11 or q!=5: continue
    assert E[0]==(0,1) and cls[0]==0 and cls[1]==1
    for rho in residues(E,cls,1,P):
        if NOLIFT or lifts(E,cls,rho): G.append((E,cls,rho))
def vec(pairs):
    v=[0]*len(PAIRS)
    for a,b in pairs: v[PI[(min(a,b),max(a,b))]]+=1
    return tuple(v)
ALLOWED=set()
for E,cls,rho in G:
    pr=[(rho[cls[a]],rho[cls[b]]) for a,b in E[1:]]
    ALLOWED.add(vec(pr)); ALLOWED.add(vec([((1-a)%P,(1-b)%P) for a,b in pr]))
DOWN=set()
for v in ALLOWED:
    for w in itertools.product(*[range(k+1) for k in v]): DOWN.add(w)
def solve(E,cls,rho):
    n=len(cls); out=0; r=rho
    inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append(i); inc[b].append(i)
    last=[max(inc[v]) for v in range(n)]
    for o in itertools.product((0,1),repeat=len(E)-1):
        tiles=[(0,1,1)]
        for (a,b),s in zip(E[1:],o):
            hb,ht=(a,b) if s==0 else (b,a)
            tiles.append((hb,ht,(r[cls[ht]]-r[cls[hb]])%P))
        ins=Counter(cls[t[1]] for t in tiles[1:]); outs=Counter(cls[t[0]] for t in tiles[1:])
        if outs[0]==0 or ins[1]==0: continue
        if any((ins[v]==0)!=(outs[v]==0) for v in range(2,P)): continue
        bal=[[0]*P for _ in range(n)]; cnt=[0]*len(PAIRS); res=[0]
        def rec(i):
            if i==len(E):
                res[0]+=1; return
            hb,ht,d=tiles[i]; w=-1 if i==0 else 1
            for xl in range(P):
                if i==0 and xl: continue
                xr=(xl+d)%P
                if i:
                    k=PI[(min(xl,xr),max(xl,xr))]; cnt[k]+=1
                    if tuple(cnt) not in DOWN: cnt[k]-=1; continue
                bal[hb][xl]+=w; bal[hb][xr]-=w; bal[ht][xr]+=w; bal[ht][xl]-=w
                if not ((last[hb]==i and any(bal[hb])) or (last[ht]==i and any(bal[ht]))): rec(i+1)
                bal[hb][xl]-=w; bal[hb][xr]+=w; bal[ht][xr]-=w; bal[ht][xl]+=w
                if i: cnt[k]-=1
        rec(0); out+=res[0]
    return out
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2])
    print('lifting graphs with residues',len(G),'x multigraphs',len(ALLOWED),'sub-multigraphs',len(DOWN),flush=True)
    tot=0; alive=[]
    for gi in range(a,min(b,len(G))):
        s=solve(*G[gi]); tot+=s
        if s: alive.append((gi,s))
    print('graphs',a,min(b,len(G)),'solutions',tot,'graphs with solutions',len(alive),alive[:20])
