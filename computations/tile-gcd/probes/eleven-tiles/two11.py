"""p = 5, 5 does not divide n, eleven tiles: how many of the 809 lifting graphs have at least two heights (other than 0 and n)
at which exactly two tiles end?  Those die by hand: by the corner law at one height the two tiles join the same two classes on the other axis, whose class
multigraph (K5 plus a second edge 01) has only one pair of parallel tiles; two such heights would be joined by both tiles of that pair,
so the two tiles would have equal sides."""
import io, contextlib, sys
from collections import Counter
sys.argv=['semi11.py','0','0']
with contextlib.redirect_stdout(io.StringIO()):
    import semi11
st=Counter(); rest=[]
for gi,(E,cls,rho) in enumerate(semi11.G):
    deg=Counter()
    for a,b in E[1:]: deg[a]+=1; deg[b]+=1
    two=sum(1 for v in range(2,len(cls)) if deg[v]==2)
    st[min(two,2)]+=1
    if two<2: rest.append(gi)
print('heights with exactly two tile ends (0, 1, at least 2):',sorted(st.items()))
tot=0
for gi in rest: tot+=semi11.solve(*semi11.G[gi])
print('remaining graphs',len(rest),'corner-law solutions',tot)
