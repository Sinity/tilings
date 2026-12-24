"""Exact replacement of the float test for m=4, k=10. stdin: raw candidates of skel (case A), arg m, optional file for certificates.
For every graph that lifts, every choice of the board edge and every choice of directions of the rectangles, decide over Q:
is there z in V (dx=dy on all S-edges) with  dy_r*dir_r > 0, dx_r*dir_r > 0 for every rectangle r, and dy_b > 0 > dx_b for the board b?
Infeasible: a Farkas certificate (nonnegative integer combination of the strict inequalities, not all coefficients 0, that is identically 0) is
found and re-checked by substitution. Feasible: a rational point is found, and all pairs of sides that are equal up to sign for EVERY feasible
point are proved equal by two certificates for the strict inequalities s_i -+ s_j > 0 and < 0."""
import sys, math, itertools
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0,__file__.rsplit('/',1)[0])
from check import parse,system,lift
from realize import int_kernel
def farkas(F):
    """F: integer vectors. Either ('cert', c): c>=0 integers, not all 0, sum c_i F_i = 0; or ('point', z): F_i.z > 0 for all i.
    Simplex phase 1 (Bland, Fractions) for: sum c_i F_i = 0, sum c_i = 1, c >= 0. The dual solution gives z."""
    d=len(F[0]); n=len(F); M=d+1
    T=[[Fr(F[i][j]) for i in range(n)]+[Fr(int(a==j)) for a in range(M)]+[Fr(0)] for j in range(d)]
    T.append([Fr(1)]*n+[Fr(int(a==d)) for a in range(M)]+[Fr(1)])
    bas=[n+j for j in range(M)]; z=[-sum(T[j][i] for j in range(M)) for i in range(n)]+[Fr(0)]*M+[-Fr(1)]
    while True:
        e=next((i for i in range(n) if z[i]<0),None)
        if e is None: break
        r=min((j for j in range(M) if T[j][e]>0),key=lambda j:(T[j][-1]/T[j][e],bas[j]))
        p=T[r][e]; T[r]=[x/p for x in T[r]]
        for j in range(M):
            if j!=r and T[j][e]: f=T[j][e]; T[j]=[a-f*b for a,b in zip(T[j],T[r])]
        f=z[e]; z=[a-f*b for a,b in zip(z,T[r])]; bas[r]=e
    if z[-1]==0:
        c=[Fr(0)]*n
        for j in range(M):
            if bas[j]<n: c[bas[j]]=T[j][-1]
        l=math.lcm(*[x.denominator for x in c]); c=[int(x*l) for x in c]
        assert min(c)>=0 and any(c) and all(sum(a*f[j] for a,f in zip(c,F))==0 for j in range(d)); return 'cert',c
    # dual: reduced cost of the artificial j is 1-y_j ; z_i = -(y.A_i) >= 0 with y.b > 0
    y=[1-z[n+j] for j in range(M)]; pt=[-y[j] for j in range(d)]
    assert all(sum(a*b for a,b in zip(f,pt))>0 for f in F); return 'point',pt
if __name__=='__main__':
    m=int(sys.argv[1]); out=open(sys.argv[2],'w') if len(sys.argv)>2 else None; tot=Counter(); ng=0
    for l in sys.stdin:
        t,k,e,y,adj,E,face,nf=parse(l); n=len(y)
        if t!='A' or math.gcd(m,*[y[u]-y[v] for u,v in E])>1: continue
        R,r=system(m,t,e,y,E,face,nf)
        if not lift(m,R,r): continue
        ng+=1; K,_=int_kernel(R,n+nf); st=Counter()
        assert all(sum(a*b for a,b in zip(row,b0))==0 for row in R for b0 in K)
        dy=[[b[v]-b[u] for b in K] for u,v in E]; dx=[[b[n+face[v,u]]-b[n+face[u,v]] for b in K] for u,v in E]
        Z=[i for i,(u,v) in enumerate(E) if (y[u]-y[v])%m==0]; S=[i for i in range(len(E)) if i not in Z]; neg=lambda f:[-a for a in f]
        if out: print('GRAPH',ng,l.strip(),file=out); print(' basis of V',K,file=out)
        for b in Z:
            rs=[i for i in Z if i!=b]
            for ds in itertools.product((1,-1),repeat=len(rs)):
                F=[dy[b],neg(dx[b])]; 
                for s,i in zip(ds,rs): F+=[dy[i],dx[i]] if s>0 else [neg(dy[i]),neg(dx[i])]
                w,c=farkas(F)
                if w=='cert':
                    st['no positive solution']+=1
                    if out: print(' board',E[b],'directions',ds,'certificate',c,file=out)
                    continue
                eq=None
                for i,j in itertools.combinations(S,2):
                    for s in (1,-1):
                        f=[p-s*q for p,q in zip(dy[i],dy[j])]
                        if sum(p*q for p,q in zip(f,c))!=0: continue
                        A=farkas(F+[f]); B=farkas(F+[neg(f)])
                        if A[0]=='cert' and B[0]=='cert': eq=(E[i],E[j],s,A[1],B[1]); break
                    if eq: break
                if eq is None:
                    zero=[E[i] for i in S if not any(dy[i])]
                    st['SURVIVES']+=1; print('SURVIVES graph',ng,'board',E[b],ds,'point',c)
                else:
                    st['two sides always equal']+=1
                    if out: print(' board',E[b],'directions',ds,'equal sides',eq,file=out)
        print('graph',ng,'edges',len(E),'dim V modulo translations',len(K)-2,dict(st),flush=True); tot+=st
    print('graphs',ng,dict(tot))
