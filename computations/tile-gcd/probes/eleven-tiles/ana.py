"""Analyse one-axis survivors: residues, integer solution space of the class laws, side types."""
import sys, re, ast, itertools
from fractions import Fraction as Fr
from collections import Counter
def load(fn):
    out=[]
    for l in open(fn):
        if not l.startswith('BAD'): continue
        m=re.match(r'BAD (\[.*?\]) (\[.*?\]) \((.*)\)$',l.strip())
        E=ast.literal_eval(m.group(1)); cls=ast.literal_eval(m.group(2))
        st=m.group(3); q=st.rsplit(',',1)[1].strip()
        out.append((E,cls,None if q=='None' else int(q),st))
    return out
def nullspace(M,ncol):
    M=[[Fr(x) for x in r] for r in M]; piv=[]; r=0
    for c in range(ncol):
        k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; pv=M[r][c]; M[r]=[x/pv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    free=[c for c in range(ncol) if c not in piv]; B=[]
    for f in free:
        v=[Fr(0)]*ncol; v[f]=Fr(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        B.append(v)
    return B
def classlaws(E,cls,BAT):
    n=len(cls); c=max(cls)+1; R=[[0]*n for _ in range(c)]
    for i,(a,b) in enumerate(E):
        w=-1 if BAT and i==0 else 1
        A,B=cls[a],cls[b]
        R[A][a]+=w;R[A][b]-=w;R[B][b]+=w;R[B][a]-=w
    return R
def residues(E,cls,BAT,p):
    """all injective rho: classes -> Z/p with rho[cls0]=0, law (3) at every height; returned up to scaling (first nonzero = 1)"""
    n=len(cls); c=max(cls)+1; res=[]
    def ok(rho):
        for v in range(n):
            s=0
            for i,(a,b) in enumerate(E):
                w=-1 if BAT and i==0 else 1
                if a==v: s+=w*(rho[cls[a]]-rho[cls[b]])
                if b==v: s+=w*(rho[cls[b]]-rho[cls[a]])
            if s%p: return False
        return True
    for rest in itertools.permutations(range(1,p),c-1):
        if rest[0]!=1: continue
        rho=(0,)+rest
        if ok(rho): res.append(rho)
    return res
if __name__=='__main__':
    fn=sys.argv[1]; BAT=int(sys.argv[2]); G=load(fn)
    print(len(G),'graphs; modulus states',Counter(g[2] for g in G))
    stat=Counter()
    for gi,(E,cls,q,st) in enumerate(G):
        n=len(cls); c=max(cls)+1
        B=nullspace(classlaws(E,cls,BAT),n)
        ps=[q] if q else [5,7,11,13]
        info=[]
        for p in ps:
            if c>p: continue
            for rho in residues(E,cls,BAT,p):
                d=[(rho[cls[b]]-rho[cls[a]])%p for a,b in E]
                typ=tuple(sorted(Counter(min(x,p-x) for x in (d[1:] if BAT else d)).items()))
                sq=sum(x*x for x in (d[1:] if BAT else d))-(d[0]**2 if BAT else 0)
                info.append((p,rho,typ,sq%p))
        stat[(n,c,len(B)-1,tuple(sorted(set((i[0],i[2],i[3]) for i in info))))]+=1
        if len(sys.argv)>3: print(gi,E,cls,'dim',len(B)-1,info)
    for k,v in sorted(stat.items()): print(v,'x  heights,classes,dim =',k[:3],' (p, types, area defect mod p):',k[3])
