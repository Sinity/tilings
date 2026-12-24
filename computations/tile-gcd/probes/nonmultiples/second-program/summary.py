"""summary.py: adds the parts in results/ and compares: counts with rooted.py (results/rooted.txt), candidates with final-run.txt."""
import glob,re,sys
from collections import Counter
here=sys.path[0]; R=here+'/results/'
rooted={}
for l in open(R+'rooted.txt'):
    w=l.split()
    if w: rooted[int(w[1]),int(w[3])]=int(w[5])
g=Counter();r=Counter()
for f in glob.glob(R+'parts/*.count'):
    for l in open(f):
        w=l.split(); g[int(w[1]),int(w[3])]+=int(w[5]); r[int(w[1]),int(w[3])]+=int(w[7])
want={k for k in rooted if 2*k[0]<=k[1]+2 and k[1]<=24}
print('parts',len(glob.glob(R+'parts/*.count')),'| graphs',sum(g.values()),'| pairs (v,e)',len(want),'| rooted counts equal:',set(r)==want and all(r[k]==rooted[k] for k in want))
for e in range(6,25): print(' e',e,'graphs',sum(c for k,c in g.items() if k[1]==e),end=';')
print()
row=re.compile(r'(?:p(\S+) )?e(\d+) (\w) k=(\d+) solutions (\d+) different (\d+) lift (\d+) \| conductance >=1 always (\d+), <=1 always (\d+), open (\d+)')
def read(pat):
    C={}
    for f in glob.glob(R+pat):
        for l in open(f):
            m=row.match(l)
            if m:
                k=(m[1],int(m[2]),m[3],int(m[4])); C[k]=[a+int(b) for a,b in zip(C.get(k,[0]*6),m.groups()[4:])]
    return C
for p in ('5','7'):
    C=read('parts/*.p'+p); print('p =',p)
    for e in range(9,25): print('  edges',e,'different:',sum(v[1] for k,v in C.items() if k[1]==e),'(case A only: %d)'%sum(v[1] for k,v in C.items() if k[1]==e and k[2]=='A'),' lift:',{k[2]+str(k[3]):v[2] for k,v in sorted(C.items(),key=str) if k[1]==e and v[2]},' open:',sum(v[5] for k,v in C.items() if k[1]==e))
C=read('all-primes/*.txt')
if C:
    print('all primes, parts',len(glob.glob(R+'all-primes/*.txt')))
    S={}
    for (p,e,c,k),v in C.items(): S[p,c,k]=[a+b for a,b in zip(S.get((p,c,k),[0]*6),v)]
    for k,v in sorted(S.items(),key=str):
        if v[2]: print('  p',*k,'solutions %d different %d lift %d conductance>=1 %d <=1 %d open %d'%tuple(v))
    print('  largest prime',max(int(re.search(r'largest prime tested (\d+)',open(f).read())[1]) for f in glob.glob(R+'all-primes/*.txt')))
    for p in ('5','7'):
        A={k[1:]:v for k,v in C.items() if k[0]==p}; Bp={k[1:]:v for k,v in read('parts/*.p'+p).items()}
        print('  equal to the single run for',p,':',all(A.get(k)==v for k,v in Bp.items()))
