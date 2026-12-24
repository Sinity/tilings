"""Second route for eleven tiles, 5 not dividing n (independent of semi11.py's search): take the 10 torus configurations of torus11.py
and put each on each of the 809 lifting level graphs (the y pairs fix the tile of every edge, up to the two tiles with y pair 01);
test the corner law at every height.  Also the same with the roles of the axes exchanged (transposed configuration)."""
import io, contextlib, sys, pickle, itertools
from collections import Counter
sys.argv=['semi11.py','0','0']
with contextlib.redirect_stdout(io.StringIO()):
    import semi11
P=5; CONTROL=[0]
sols=pickle.load(open('torus11.pkl','rb'))
def fits(E,cls,rho,conf):
    n=len(cls); by=Counter(); tiles={}
    for xe,ye in conf: tiles.setdefault(ye,[]).append(xe)
    edges=E[1:]; yp=[tuple(sorted((rho[cls[a]],rho[cls[b]]))) for a,b in edges]
    if Counter(yp)!=Counter(ye for xe,ye in conf): return 0
    dbl=[i for i,e in enumerate(yp) if e==(0,1)]
    good=0
    for perm in itertools.permutations(tiles[(0,1)]):
        bal=[[0]*P for _ in range(n)]
        bal[0][0]-=1; bal[0][1]+=1; bal[1][1]-=1; bal[1][0]+=1      # board, weight -1, from (0,0) to (1,1)
        k=0
        for i,(a,b) in enumerate(edges):
            if yp[i]==(0,1): xa,xb=perm[k]; k+=1
            else: xa,xb=tiles[yp[i]][0]
            d=(xb-xa)%P
            lo,hi=(a,b) if (rho[cls[b]]-rho[cls[a]])%P==d else (b,a)
            assert (rho[cls[hi]]-rho[cls[lo]])%P==d
            bal[lo][xa]+=1; bal[lo][xb]-=1; bal[hi][xb]+=1; bal[hi][xa]-=1
        # control: summed over the heights of a class the balance is the torus corner law, which holds for conf
        for X in range(P):
            assert not any(sum(bal[v][x] for v in range(n) if rho[cls[v]]==X) for x in range(P))
        CONTROL[0]+=1
        if not any(any(r) for r in bal): good+=1
    return good
tot=0
for conf in sols:
    tr=tuple(sorted((ye,xe) for xe,ye in conf))
    for E,cls,rho in semi11.G:
        tot+=fits(E,cls,rho,conf)+fits(E,cls,rho,tr)
print('placements tested (each satisfies the corner law summed over every class)',CONTROL[0])
print('torus configurations',len(sols),'level graphs',len(semi11.G),'placements with the corner law at every height:',tot)
