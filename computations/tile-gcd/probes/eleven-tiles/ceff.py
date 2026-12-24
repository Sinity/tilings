"""Class multigraph of each survivor, and the effective conductance between the two ends of the board (square, p not | n).
Dead if conductance <= 1 (Cauchy-Schwarz with the area), as in Theorem 6.2."""
import sys
from fractions import Fraction as Fr
from collections import Counter
from ana import load, nullspace
def det(M):
    M=[r[:] for r in M]; n=len(M); d=Fr(1)
    for c in range(n):
        k=next((i for i in range(c,n) if M[i][c]!=0),None)
        if k is None: return Fr(0)
        if k!=c: M[c],M[k]=M[k],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]
            M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return d
def ceff(edges,c,s,t):
    L=[[Fr(0)]*c for _ in range(c)]
    for a,b in edges:
        L[a][a]+=1;L[b][b]+=1;L[a][b]-=1;L[b][a]-=1
    # conductance = det(L minus row/col s) / det(L minus rows/cols s,t)
    idx=[i for i in range(c) if i!=s]
    A=[[L[i][j] for j in idx] for i in idx]
    idx2=[i for i in idx if i!=t]
    B=[[L[i][j] for j in idx2] for i in idx2]
    return det(A)/det(B) if idx2 else det(A)
G=load(sys.argv[1]); st=Counter()
for gi,(E,cls,q,_) in enumerate(G):
    c=max(cls)+1
    ce=[tuple(sorted((cls[a],cls[b]))) for a,b in E[1:]]
    C=ceff(ce,c,cls[E[0][0]],cls[E[0][1]])
    key=(len(E)-1,q,tuple(sorted(Counter(ce).items())),(cls[E[0][0]],cls[E[0][1]]),str(C))
    st[key]+=1
for k,v in sorted(st.items(),key=str): print(v,'x tiles',k[0],'p',k[1],'class edges',k[2],'board',k[3],'C_eff',k[4])
