"""Survivors of refine.py: distance phi from the class of height 0 in the class graph is 3 at the class of height n, and changes by <=1 on an edge.
Then 3n = sum s*dphi <= sum s, so sum s^2 > n^2 for nine different sides: impossible."""
import ast,re
for M in (6,9):
    c=0
    for l in open('R%d.txt'%M):
        i=l.index('['); j=l.index(')]')+2; E=ast.literal_eval(l[i:j]); r,n,a,b=re.match(r' (\[.*\]) (\d+) (\d+) (\d+)',l[j:]).groups(); r=ast.literal_eval(r)
        d={r[int(a)]:0}; q=[r[int(a)]]
        for x in q:
            for u,v in E:
                for s,t in((u,v),(v,u)):
                    if r[s]==x and r[t] not in d: d[r[t]]=d[x]+1; q.append(r[t])
        assert d[r[int(b)]]==3 and len(E)==9 and all(abs(d[r[u]]-d[r[v]])<=1 for u,v in E); c+=1
    print('M =',M,':',c,'survivors, all with distance 3')
