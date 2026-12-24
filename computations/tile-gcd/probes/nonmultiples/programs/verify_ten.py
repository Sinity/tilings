"""Independent check of results/m4-ten-exact/certificates.txt (no shared code). For every graph: rebuild faces and equations; every board edge and all
directions must be present; the certificate combination must vanish on the solution space (tested as: adding it does not raise the rank of the equations)."""
import sys, ast
from fractions import Fraction as Fr
def rank(M):
    M=[[Fr(x) for x in r] for r in M]; k=0
    for c in range(len(M[0])):
        p=next((i for i in range(k,len(M)) if M[i][c]),None)
        if p is None: continue
        M[k],M[p]=M[p],M[k]
        for i in range(k+1,len(M)):
            if M[i][c]: f=M[i][c]/M[k][c]; M[i]=[a-f*b for a,b in zip(M[i],M[k])]
        k+=1
    return k
G=0; done=0; seen=None
def close():
    if seen is not None:
        want={(b,tuple(d)) for b in Z for d in __import__('itertools').product((1,-1),repeat=len(Z)-1)}
        assert seen==want,(len(seen),len(want))
for l in open(sys.argv[1]):
    if l.startswith('GRAPH'):
        close(); G+=1; h,ys,ad=l.split('|'); y=list(map(int,ys.split())); adj=[list(map(int,a.split(','))) for a in ad.split()]; n=len(adj); y=y[:n]
        # corners: the face to the left of the dart u->v is the orbit of (u,v)->(v, successor of u around v)
        lab={}; nf=0
        for u in range(n):
            for v in adj[u]:
                if (u,v) in lab: continue
                a,b=u,v
                while (a,b) not in lab: lab[a,b]=nf; a,b=b,adj[b][(adj[b].index(a)+1)%len(adj[b])]
                nf+=1
        E=[(u,v) for u in range(n) for v in adj[u] if u<v]; assert n-len(E)+nf==2
        def form(p,q,o=0): r=[0]*(n+nf); r[o+q]+=1; r[o+p]-=1; return r
        H={e:form(*e) for e in E}; X={(u,v):form(lab[u,v],lab[v,u],n) for u,v in E}
        Z=[e for e in E if (y[e[0]]-y[e[1]])%4==0]; assert len(E)-len(Z)==10
        eqs=[[a-b for a,b in zip(H[e],X[e])] for e in E if e not in Z]; rk=rank(eqs)
        for v in range(n): assert sum(y[u]-y[v] for u in adj[v])%4==0
        seen=set()
    elif l.startswith(' board'):
        s=l.split('board ')[1]; b=ast.literal_eval(s[:s.index(' directions')]); d=ast.literal_eval(s.split('directions ')[1].split(' certificate')[0]); c=ast.literal_eval(s.split('certificate ')[1])
        F=[H[b],[-a for a in X[b]]]
        for q,e in zip(d,[e for e in Z if e!=b]): F+=[[q*a for a in H[e]],[q*a for a in X[e]]]
        assert len(c)==len(F) and min(c)>=0 and max(c)>0
        f=[sum(p*q[j] for p,q in zip(c,F)) for j in range(n+nf)]
        assert not any(f) or rank(eqs+[f])==rk; seen.add((b,tuple(d))); done+=1
close(); print('graphs',G,'certificates',done,'all correct and complete')
