"""m = 4, k = 10, 4 | n: the last test without floats. For every lifted candidate and every zero edge as board, random conductances
of the other zero edges modulo p = 2^61-1 (two rounds): a side 0, or two nonmultiples equal up to sign, at both points
means that this holds identically (error below 1e-30), so no positive ratios help. stdin: skel output."""
import sys,random,math
sys.path.insert(0,'../programs')
import check as C
p=2**61-1;R=random.Random(5);n=0
for l in sys.stdin:
    t,k,b,y,adj,E,face,nf=C.parse(l)
    if math.gcd(4,*[y[u]-y[v] for u,v in E])>1: continue
    M,r=C.system(4,t,b,y,E,face,nf)
    if not C.lift(4,M,r): continue
    n+=1;Zs=[i for i,(u,v) in enumerate(E) if y[u]==y[v]];res=[]
    for e in Zs:
        why=None
        for _ in range(2):
            N=len(y);A=[[0]*(N+1) for _ in range(N)];s,q=E[e]
            for i,(u,v) in enumerate(E):
                if i==e: continue
                c=R.randrange(1,p) if i in Zs else 1
                A[u][u]+=c;A[v][v]+=c;A[u][v]-=c;A[v][u]-=c
            A[s]=[int(j==s) for j in range(N+1)];A[q]=[int(j==q) for j in range(N)]+[1]
            for i in range(N):
                j=next(j for j in range(i,N) if A[j][i]%p);A[i],A[j]=A[j],A[i];z=pow(A[i][i],-1,p);A[i]=[a*z%p for a in A[i]]
                for j in range(N):
                    if j!=i and A[j][i]%p: g=A[j][i];A[j]=[(a-g*b)%p for a,b in zip(A[j],A[i])]
            h=[A[i][N] for i in range(N)];d=[(h[u]-h[v])%p for u,v in E];S=[min(d[i],p-d[i]) for i in range(len(E)) if i not in Zs]
            w='zero side' if 0 in d else 'equal sides' if len(set(S))<len(S) else 'POSSIBLE'
            why=w if why in(None,w) else 'POSSIBLE'
        res.append(why)
    print('edges',len(E),'boards',res)
print('candidates',n)
