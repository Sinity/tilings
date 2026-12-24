"""Nine nonmultiples of 3 which are ALL the nonmultiples of M (M=6 or 9), 3 | n.
Refine the 524 one-axis graphs for p=3 to classes mod M: level law mod M, integer class laws, lift, distinctness.
Usage: refine.py M  ; writes survivors to R<M>.txt"""
import sys, itertools, ast, re
from collections import Counter
from ana import load, nullspace
from intsolve import int_solvable
M=int(sys.argv[1]); G=load('L3_9'); st=Counter(); out=open('R%d.txt'%M,'w')
seen=set()
for gi,(E,cls,q,_) in enumerate(G):
    N=len(cls); st['input',max(cls)+1,len(E)]+=1
    if max(cls)>2: continue
    assert len(E)==9
    nb=[[] for _ in range(N)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    alive=set()
    for t in itertools.product(range(M//3),repeat=N):
        r=[cls[v]+3*t[v] for v in range(N)]
        if r[0]>=3: continue            # translation by 3: class of height 0 of the list in 0..2
        fl=[sum(r[v]-r[u] for u in nb[v])%M for v in range(N)]
        for n in ([0,3] if M==6 else [0,3,6]):
            if n==0:
                if any(fl): continue
                src=[(None,None)]
            else:
                bad=[v for v in range(N) if fl[v]]
                if len(bad)!=2: continue
                src=[(a,b) for a,b in (bad,bad[::-1]) if (r[b]-r[a]-n)%M==0 and (fl[a]+n)%M==0 and (fl[b]-n)%M==0]
            for a,b in src:
                st['level law mod M',n]+=1
                sides=[(r[v]-r[u])%M for u,v in E]
                odd=sum(s%2 for s in sides)
                if M==6 and odd!=(9 if n else 8): continue
                st['parity count ok',n]+=1
                # integer class laws. unknown heights h_v ; n = h_b-h_a
                R=[]
                for c in range(M):
                    row=[0]*N
                    for v in range(N):
                        if r[v]==c:
                            for u in nb[v]: row[v]+=1; row[u]-=1
                    if n:
                        if c==r[b]: row[b]-=1; row[a]+=1
                        if c==r[a]: row[b]+=1; row[a]-=1
                    if any(row): R.append(row)
                # generic distinctness
                B=nullspace(R,N) if R else None
                def forced(lin): return all(sum(x*y for x,y in zip(lin,w))==0 for w in B)
                def L(*ps):
                    x=[0]*N
                    for v,s in ps: x[v]+=s
                    return x
                if B is not None:
                    if any(forced(L((u,1),(v,-1))) for u in range(N) for v in range(u)): continue
                    if any(forced(L((E[i][0],1),(E[i][1],-1),(E[j][0],-s),(E[j][1],s))) for i in range(9) for j in range(i) for s in (1,-1)): continue
                st['distinct',n]+=1
                if R:
                    rr=[sum(x*y for x,y in zip(row,r)) for row in R]
                    assert all(z%M==0 for z in rr)
                    if not int_solvable(R,[-z//M for z in rr]): continue
                st['lift',n]+=1
                alive.add(n)
                print(gi,E,r,n,a,b,file=out)
    for n in alive: st['graphs',n]+=1
for k,v in sorted(st.items(),key=str): print(k,v)
