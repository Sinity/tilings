"""p = 5, 5 does not divide n, eleven nonmultiples, scaled so that n = 1 mod 5.  Both axes have the class multigraph
M = K5 plus a second edge 01 (all 809 lifting survivors).  A tile is a pair (x edge, y edge) of M with the same difference up to sign;
its corners on the torus (Z/5)^2 do not depend on which end is called left.  Torus corner law: the corners of the eleven tiles
cancel against those of the board, a tile of weight -1 from (0,0) to (1,1).  Enumerates all bijections between x edges and y edges."""
import itertools
from collections import Counter
P=5
M=[(a,b) for a in range(P) for b in range(a+1,P)]+[(0,1)]
def typ(e): return min((e[1]-e[0])%P,(e[0]-e[1])%P)
E1=[e for e in M if typ(e)==1]; E2=[e for e in M if typ(e)==2]
def corners(xe,ye,w,c):
    a,b=xe; d=(b-a)%P
    c0,c1=ye
    if (c1-c0)%P!=d: c0,c1=c1,c0
    assert (c1-c0)%P==d
    c[(a,c0)]+=w; c[(b,c1)]+=w; c[(b,c0)]-=w; c[(a,c1)]-=w
sols=set(); n=0
for p1 in itertools.permutations(range(len(E1))):
    c1=Counter(); corners((0,1),(0,1),-1,c1)
    for i,j in enumerate(p1): corners(E1[i],E1[j],1,c1)
    for p2 in itertools.permutations(range(len(E2))):
        n+=1
        c=Counter(c1)
        for i,j in enumerate(p2): corners(E2[i],E2[j],1,c)
        if not any(c.values()):
            sols.add(tuple(sorted([(E1[i],E1[j]) for i,j in enumerate(p1)]+[(E2[i],E2[j]) for i,j in enumerate(p2)])))
print('bijections',n,'torus configurations with the corner law',len(sols))
for s in sorted(sols)[:6]: print(s)
import pickle; pickle.dump(sorted(sols),open('torus11.pkl','wb'))
