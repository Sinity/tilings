from collections import Counter
from ana import load, residues
G=load('L100'); st=Counter(); stA=Counter()
for gi,(E,cls,q,_) in enumerate(G):
    rho=residues(E,cls,0,5)[0]
    c=max(cls)+1
    deg=Counter()
    for a,b in E: deg[a]+=1; deg[b]+=1
    # normalise type B so that class multiset is that of B: find affine map
    key=tuple(sorted(tuple(sorted(deg[v] for v in range(len(cls)) if cls[v]==x)) for x in range(c)))
    if c==4: st[key]+=1
    else: stA[key]+=1
print('B: degrees of heights per class'); 
for k,v in sorted(st.items()): print(v,k)
print('A:')
for k,v in sorted(stA.items()): print(v,k)
