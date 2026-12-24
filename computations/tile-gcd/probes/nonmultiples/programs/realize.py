"""Complete a skeleton candidate to a perfect squared square.
usage: realize.py m catalogue.pkl seconds outfile [rect] < candidate lines.  With 'rect' (case A) W and H are independent.   Exact integers for everything that is kept."""
import sys,pickle,random,time,math
from fractions import Fraction as Fr
from math import gcd
sys.path.insert(0,__file__.rsplit('/',1)[0])
from check import parse,system,realsol
def int_kernel(A,n):
    """basis of the integer kernel; and echelon data to solve A z = c"""
    U=[[int(i==j) for j in range(n)] for i in range(n)]   # columns ops: rows of U are the vectors
    cols=[[r[j] for r in A] for j in range(n)]; col=0; piv=[]
    for r in range(len(A)):
        while True:
            nz=[j for j in range(col,n) if cols[j][r]]
            if len(nz)<=1: break
            j0=min(nz,key=lambda j:abs(cols[j][r]))
            for j in nz:
                if j!=j0:
                    q=cols[j][r]//cols[j0][r]
                    cols[j]=[a-q*b for a,b in zip(cols[j],cols[j0])]; U[j]=[a-q*b for a,b in zip(U[j],U[j0])]
        if nz:
            j=nz[0]; cols[j],cols[col]=cols[col],cols[j]; U[j],U[col]=U[col],U[j]; piv.append((r,col)); col+=1
    def solve(c):
        c=c[:]; z=[0]*n
        for r,j in piv:
            if c[r]%cols[j][r]: return None
            w=c[r]//cols[j][r]; c=[a-w*b for a,b in zip(c,cols[j])]; z=[a+w*b for a,b in zip(z,U[j])]
        return z if not any(c) else None
    return U[col:],solve
def lll(B):
    B=[b[:] for b in B]; n=len(B)
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    def gs():
        G=[];mu=[[Fr(0)]*n for _ in range(n)]
        for i in range(n):
            v=[Fr(x) for x in B[i]]
            for j in range(i):
                mu[i][j]=dot(B[i],G[j])/dot(G[j],G[j]); v=[a-mu[i][j]*b for a,b in zip(v,G[j])]
            G.append(v)
        return G,mu
    k=1
    while k<n:
        for j in range(k-1,-1,-1):
            G,mu=gs(); q=round(mu[k][j])
            if q: B[k]=[a-q*b for a,b in zip(B[k],B[j])]
        G,mu=gs()
        if dot(G[k],G[k])>=(Fr(3,4)-mu[k][k-1]**2)*dot(G[k-1],G[k-1]): k+=1
        else: B[k],B[k-1]=B[k-1],B[k]; k=max(k-1,1)
    G,_=gs(); return B,[[float(x) for x in g] for g in G]
class Filler:
    def __init__(s,cat):
        s.cat=[c for c in cat]; s.by={}
        for i,(W,H,T) in enumerate(s.cat):
            g=gcd(W,H); s.by.setdefault((W//g,H//g),[]).append(i)
        s.memo={}
    def fills(s,p,q,depth=1):
        """fillings of ratio width/height=p/q (reduced): list of tile lists with integer dims (W,H,T)"""
        key=(p,q,depth)
        if key in s.memo: return s.memo[key]
        out=[s.cat[i] for i in s.by.get((p,q),[])]
        def join(kind,a,b):
            W1,H1,T1=a;W2,H2,T2=b
            if kind=='H': l=H1*H2//gcd(H1,H2); f,g=l//H1,l//H2; W,H=W1*f+W2*g,l; T=[(x*f,y*f,r*f) for x,y,r in T1]+[(x*g+W1*f,y*g,r*g) for x,y,r in T2]
            else: l=W1*W2//gcd(W1,W2); f,g=l//W1,l//W2; W,H=l,H1*f+H2*g; T=[(x*f,y*f,r*f) for x,y,r in T1]+[(x*g,y*g+H1*f,r*g) for x,y,r in T2]
            S=[r for _,_,r in T]
            if len(set(S))<len(S): return
            d=gcd(W,H,*S); out.append((W//d,H//d,[(x//d,y//d,r//d) for x,y,r in T]))
        if depth>=1:
            for (a,b),L in s.by.items():
                # p/q - a/b
                u=p*b-a*q
                if u>0:
                    v=q*b; g=gcd(u,v)
                    if (u//g,v//g) in s.by:
                        for i in L[:3]:
                            for j in s.by[u//g,v//g][:3]: join('H',s.cat[i],s.cat[j])
                u=q*a-b*p
                if u>0:
                    v=p*a; g=gcd(u,v)
                    if (v//g,u//g) in s.by:
                        for i in L[:3]:
                            for j in s.by[v//g,u//g][:3]: join('V',s.cat[i],s.cat[j])
                if len(out)>40: break
            sq=(1,1,[(0,0,1)])
            if p>q:
                g=gcd(p-q,q)
                for F in s.fills((p-q)//g,q//g,depth-1)[:10]: join('H',sq,F)
            if q>p:
                g=gcd(q-p,p)
                for F in s.fills(p//g,(q-p)//g,depth-1)[:10]: join('V',sq,F)
        s.memo[key]=out; return out
def main():
    RECT=len(sys.argv)>5; m=int(sys.argv[1]); P=next(p for p in range(2,m+1) if m%p==0); F=Filler(pickle.load(open(sys.argv[2],'rb'))); limit=float(sys.argv[3]); out=open(sys.argv[4],'w')
    lines=sys.stdin.read().splitlines(); found=None
    for ln,l in enumerate(lines):
        typ,k,e0,y,adj,E,face,nf=parse(l); n=len(y)
        S=[i for i in range(len(E)) if i!=e0 and (y[E[i][0]]-y[E[i][1]])%m]
        Z=[i for i in range(len(E)) if i!=e0 and i not in S]
        for e in ([e0] if e0>=0 else Z):
            t0=time.time(); ZZ=[i for i in Z if i!=e]
            R,r=system(m,typ,e0,y,E,face,nf); N=n+nf
            def bd(e):
                u,v=E[e]; q=[0]*N; q[v]+=1;q[u]-=1;q[n+face[v,u]]+=1;q[n+face[u,v]]-=1; return q
            if typ=='A' and not RECT: R=R+[bd(e)]
            R=R+[[int(j==0) for j in range(N)],[int(j==n) for j in range(N)]]
            r=[c-r[0] for c in r[:n]]+[c-r[n] for c in r[n:]]
            rr=[sum(a*b for a,b in zip(q,r)) for q in R]
            if any(z%m for z in rr): continue
            K,solve=int_kernel(R,N); z=solve([-c//m for c in rr])
            if z is None: print(ln,typ,k,'pole',e,'no lift with W=H'); continue
            z0=[a+m*b for a,b in zip(r,z)]; K,G=lll([[m*c for c in b] for b in K]); g2=[sum(c*c for c in g) for g in G]
            tries=0; ok=0; best=None
            s,t=E[e]
            while time.time()-t0<limit:
                tries+=1
                c=[1.0]*len(E); 
                for i in ZZ: c[i]=math.exp(random.gauss(0,.8))
                lo,hi=1e-3,1e3
                f=lambda q:realsol(n,E,e,[c[i]*(q if i in ZZ else 1) for i in range(len(E))])
                try:
                    if RECT: lo=hi=1.0
                    elif not ZZ or f(lo)[1]>1 or f(hi)[1]<1: continue
                    for _ in range(0 if RECT else 40):
                        md=math.sqrt(lo*hi)
                        if f(md)[1]<1: lo=md
                        else: hi=md
                except (ZeroDivisionError,OverflowError): continue
                cc=[c[i]*(lo if i in ZZ else 1) for i in range(len(E))]
                yy,CC=realsol(n,E,e,cc)
                x={0:0.0}; todo=[0]; nb={}
                for i,(u,v) in enumerate(E):
                    d=(yy[v]-yy[u])*(cc[i] if i!=e else -CC); a,b=face[v,u],face[u,v]
                    nb.setdefault(b,[]).append((a,d)); nb.setdefault(a,[]).append((b,-d))
                while todo:
                    q=todo.pop()
                    for a,d in nb[q]:
                        if a not in x: x[a]=x[q]+d; todo.append(a)
                w=[yy[i]-yy[0] for i in range(n)]+[x[i] for i in range(nf)]
                for sgn in (1,-1):
                  for size in (60,90,130,190,280,400):
                    size*=m/4
                    d=[z0[i]-sgn*size*w[i] for i in range(N)]; zz=z0[:]
                    for j in range(len(K)-1,-1,-1):
                        q=round(sum(a*b for a,b in zip(d,G[j]))/g2[j])
                        if q: d=[a-q*b for a,b in zip(d,K[j])]; zz=[a-q*b for a,b in zip(zz,K[j])]
                    dy=[zz[v]-zz[u] for u,v in E]; dx=[zz[n+face[v,u]]-zz[n+face[u,v]] for u,v in E]
                    if dy[e]*dx[e]>=0 or any(dy[i]*dx[i]<=0 for i in ZZ) or any(dy[i]==0 for i in S): continue
                    sd=[abs(dy[i]) for i in S]
                    if len(set(sd))<len(sd): continue
                    ok+=1; rat=[]
                    for i in ZZ:
                        a,b=abs(dx[i]),abs(dy[i]); g=gcd(a,b); rat.append((a//g,b//g,a,b,i))
                    if max(max(a[0],a[1]) for a in rat)>250: continue
                    if not attempt(F,m,P,n,face,E,S,rat,zz,dx,dy,e,out,l): 
                        continue
                    found=1
            print(ln,typ,k,'pole',e,'rects',len(ZZ),'lattice dim',len(K),'tries',tries,'positive',ok,'found',found,flush=True)
BEST=10**99
def attempt(F,m,P,n,face,E,S,rat,zz,dx,dy,e,out,l):
    vm=0;q=m
    while q%P==0: q//=P; vm+=1
    def v(a):
        c=0
        while a%P==0: a//=P; c+=1
        return c
    choice=[]
    for a,b,A,B,i in sorted(rat,key=lambda r:-max(r[0],r[1])):
        L=[f for f in F.fills(a,b) if v(A)-v(f[0])>=vm]
        if a==b: L=[(1,1,[(0,0,1)])]+L
        if not L: return False
        choice.append((i,A,B,L))
    global BEST
    side=abs(dy[e]); combos=[]
    import itertools
    q=[sorted(L,key=lambda f:f[0]//gcd(f[0],A))[:12] for i,A,B,L in choice]
    for fs in itertools.product(*q):
        t=1
        for f,(i,A,B,_) in zip(fs,choice): w=f[0]//gcd(f[0],A); t=t*w//gcd(t,w)
        if t%P and t*side<BEST: combos.append((t,random.random(),fs))
        if len(combos)>20000: break
    for t,_,fs in sorted(combos,key=lambda c:c[:2])[:60]:
        sel=[(i,A,B,f) for f,(i,A,B,_) in zip(fs,choice)]
        T=[]
        def pos(i):
            u,w=E[i]; return min(zz[n+face[u,w]],zz[n+face[w,u]]),min(zz[u],zz[w])
        for i in S: x0,y0=pos(i); T.append((t*x0,t*y0,t*abs(dy[i])))
        for i,A,B,f in sel:
            x0,y0=pos(i); g=t*A//f[0]; assert g*f[0]==t*A and g*f[1]==t*B
            T+=[(t*x0+g*x,t*y0+g*yy,g*r) for x,yy,r in f[2]]
        sd=[r for *_,r in T]
        if len(set(sd))<len(sd): continue
        x0=min(a[0] for a in T); y0=min(a[1] for a in T); T=[(a-x0,b-y0,c) for a,b,c in T]
        g=gcd(*sd); T=sorted((a//g,b//g,c//g) for a,b,c in T); N=(t*abs(dx[e])//g,t*abs(dy[e])//g)
        if N[1]>=BEST: continue
        BEST=N[1]; out.seek(0); out.truncate()
        print('FOUND board',*N,'tiles',len(T),'scale',t)
        print('# candidate:',l,file=out); print('skeleton side',abs(dy[e]),'squares',sorted(abs(dy[i]) for i in S),'rectangles',[(r[2],r[3]) for r in rat],file=sys.stdout)
        print(*N,file=out)
        for a in T: print(*a,file=out)
        out.flush(); return True
    return False
if __name__=="__main__": main()
