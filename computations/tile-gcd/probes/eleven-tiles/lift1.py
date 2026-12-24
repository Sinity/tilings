"""One axis only: do the residues of a surviving level graph lift to integer heights satisfying the class laws?
Heights h = u*rho + 5z, R h = 0  <=>  R z = -u (R rho)/5 has an integer solution.  Also the cut formula."""
import sys
from collections import Counter
from ana import load, residues, classlaws
from intsolve import int_solvable
fn=sys.argv[1]; BAT=int(sys.argv[2]); ps=[int(z) for z in sys.argv[3:]]
G=load(fn); st=Counter()
for gi,(E,cls,q,_) in enumerate(G):
    for p in ([q] if q else ps):
        if max(cls)+1>p: continue
        for rho in residues(E,cls,BAT,p):
            R=classlaws(E,cls,BAT)
            rv=[rho[cls[v]] for v in range(len(cls))]
            Rr=[sum(a*b for a,b in zip(row,rv)) for row in R]
            assert all(z%p==0 for z in Rr)
            ok=int_solvable(R,[-z//p for z in Rr])
            # cut formula: sum delta^2 = 2p * Phi (mod p^2), Phi = sum of |delta| over tiles whose short arc crosses the cut
            dl=[]; phi=[0]*p
            for i,(a,b) in enumerate(E):
                w=-1 if BAT and i==0 else 1
                x,y=rho[cls[a]],rho[cls[b]]
                d=(y-x)%p
                if d>p//2: x,y,d=y,x,p-d
                dl.append(w*d*d)
                for k in range(d): phi[(x+k)%p]+=w*d
            cut=all((sum(dl)-2*p*f)%(p*p)==0 for f in phi)
            st[(p,len(E)-BAT,max(cls)+1,'lift' if ok else 'no lift','cut formula holds' if cut else 'cut formula fails')]+=1
for k,v in sorted(st.items()): print(v,'x',k)
