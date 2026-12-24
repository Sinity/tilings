import sys
from collections import Counter
from ana import load, residues
G=load('L100'); st=Counter()
for gi,(E,cls,q,_) in enumerate(G):
    rr=residues(E,cls,0,5)
    assert len(rr)==1
    rho=rr[0]
    ce=tuple(sorted(Counter(tuple(sorted((rho[cls[a]],rho[cls[b]]))) for a,b in E).items()))
    st[ce]+=1
def canon(ce):
    best=None
    for c in (1,2,3,4):
        for t in range(5):
            m=tuple(sorted((tuple(sorted(((a*c+t)%5,(b*c+t)%5))),n) for (a,b),n in ce))
            if best is None or m<best: best=m
    return best
st2=Counter()
for ce,v in st.items(): st2[canon(ce)]+=v
for k,v in sorted(st2.items()): print(v,k)
