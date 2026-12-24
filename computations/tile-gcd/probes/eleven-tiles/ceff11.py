"""Eleven-tile survivors of lev5.py 11 1 2 (square, p not | n): conductance test.
Dead if the effective conductance of the class multigraph between the two ends of the board is <= 1."""
import sys
from fractions import Fraction as Fr
from collections import Counter
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from ceff import ceff
from ana import load
G=load(sys.argv[1]); st=Counter(); alive=[]
for gi,(E,cls,q,_) in enumerate(G):
    c=max(cls)+1
    ce=[tuple(sorted((cls[a],cls[b]))) for a,b in E[1:]]
    loops=sum(1 for a,b in ce if a==b)
    C=ceff([e for e in ce if e[0]!=e[1]],c,cls[E[0][0]],cls[E[0][1]])
    v='dead' if C<=1 else 'alive'
    st[(len(E)-1,q,v,str(C) if C>1 else ('=1' if C==1 else '<1'))]+=1
    if C>1: alive.append(gi)
for k,v in sorted(st.items(),key=str): print(v,'graphs: tiles',k[0],'p',k[1],k[2],'C_eff',k[3])
print('alive indices',len(alive))
import pickle; pickle.dump(alive,open('alive11.pkl','wb'))
