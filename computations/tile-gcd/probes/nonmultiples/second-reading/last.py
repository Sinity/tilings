"""python3 last.py WORKFOLDER : (1) own lifting test against check.py on all listed candidates up to 16 edges;
(2) the skeletons of the two examples of case B are in the search output."""
import sys,subprocess,random
sys.path.insert(0,'../programs')
from reduce import *
squares_to=lambda ts,m:[[x,y,s,s,s%m!=0] for x,y,s in ts]
import check as C
W=sys.argv[1]
def kernel(R,n):
    """integer kernel by unimodular column operations"""
    A=[r[:] for r in R];U=[[int(i==j) for j in range(n)] for i in range(n)];c0=0
    for r in A:
        while True:
            nz=[j for j in range(c0,n) if r[j]]
            if len(nz)<=1: break
            p=min(nz,key=lambda j:abs(r[j]))
            for j in nz:
                if j!=p:
                    q=r[j]//r[p]
                    for M in(A,U):
                        for w in M: w[j]-=q*w[p]
        if nz:
            for M in(A,U):
                for w in M: w[c0],w[nz[0]]=w[nz[0]],w[c0]
            c0+=1
    return [[U[i][j] for i in range(n)] for j in range(c0,n)]
def inspan(K,r,m,p):
    """r in the span of K over Z/m, m a power of p (pivot of least valuation)"""
    K=[[a%m for a in v] for v in K];r=[a%m for a in r];n=len(r);cols=set(range(n))
    val=lambda a:99 if a%m==0 else next(i for i in range(9) if a%p**(i+1))
    while True:
        best=min(((val(v[j]),i,j) for i,v in enumerate(K) for j in cols),default=(99,0,0))
        if best[0]==99: return all(r[j]==0 for j in cols)
        e,i,j=best;v=K.pop(i);u=pow(v[j]//p**e,-1,m)
        v=[a*u%m for a in v]                    # v[j]=p^e, all other entries in the open columns are divisible by p^e
        if r[j]%p**e: return False
        K=[[(a-w[j]//p**e*b)%m for a,b in zip(w,v)] for w in K];K.append([a*(m//p**e)%m for a in v])
        q=r[j]//p**e;r=[(a-q*b)%m for a,b in zip(r,v)];cols.discard(j)
for m,p in((2,2),(3,3),(4,2),(5,5),(7,7)):
    n=ok=lf=0
    for e in range(10,17):
        L=open(f'{W}/raw.{m}.{e}').read().splitlines();random.Random(e).shuffle(L)
        for l in L[:700]:
            t,k,b,y,adj,E,face,nf=C.parse(l)
            try: R,r=C.system(m,t,b,y,E,face,nf)
            except AssertionError: print('assert',l);continue
            a=bool(C.lift(m,R,r));q=inspan(kernel(R,len(r)),r,m,p);n+=1;ok+=a==q;lf+=q
    print('lift, m',m,'candidates',n,'agree',ok,'liftable',lf)
for f,m,P,X,k in(('../programs/results/p5-twelve.txt',5,5,1,12),('../programs/results/m4-eleven.txt',4,2,2,11)):
    L=[l.split() for l in open(f) if l.strip() and l[0]!='#'];w=int(L[0][0]);tl=squares_to([tuple(map(int,l)) for l in L[1:]],m)
    ts,a,b=reduce(tl,m,False);adj,y=graph(ts,a,b,m,False);E=len(ts)+1;V=len(adj)
    if V>E+2-V: adj,y=graph(T(ts),b,a,m,False);V=len(adj)
    out=subprocess.run(f'./plantri -pc2m3 -e{E} {V} 2>/dev/null | ./skel {P} {X} -1 {k} 2>/dev/null',shell=True,cwd=W,capture_output=True,text=True).stdout.splitlines()
    mine=code(adj,y,m);hit=0
    for l in out:
        t,kk,e,yy,ad,EE,face,nf=C.parse(l);s=set(EE[e])
        hit+=code([[(v,'B' if {u,v}==s else 'Z' if yy[u]==yy[v] else 'S') for v in r] for u,r in enumerate(ad)],yy,m)==mine
    print(f,'V',V,'edges',E,'lines of the search',len(out),'equal to the reduced example:',hit)
