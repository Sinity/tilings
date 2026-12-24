"""For lifted case-A candidates: exact linear identities dy_r = -dx_r on the solution space V (stdin raw candidates, arg m).
A zero edge r with this identity cannot be a rectangle (sizes positive), so it is the board; then W=H and the energy law
sum_S s^2 + sum_rect area = W*H is tested through the quadratic form q = sum_S s^2 (printed: sides forced equal when the other zero edges vanish)."""
import sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from check import *
from realize import int_kernel
m=int(sys.argv[1])
for l in sys.stdin:
    t,k,e,y,adj,E,face,nf=parse(l); n=len(y)
    if t!='A' or math.gcd(m,*[y[u]-y[v] for u,v in E])>1: continue
    R,r=system(m,t,e,y,E,face,nf)
    if not lift(m,R,r): continue
    K,_=int_kernel(R,n+nf)
    dy=[[b[v]-b[u] for b in K] for u,v in E]; dx=[[b[n+face[v,u]]-b[n+face[u,v]] for b in K] for u,v in E]
    Z=[i for i,(u,v) in enumerate(E) if (y[u]-y[v])%m==0]; S=[i for i in range(len(E)) if i not in Z]
    neg=[E[i] for i in Z if all(a==-b for a,b in zip(dy[i],dx[i]))]
    # negative definite pairing: dy_r = -c dx_r with c>0 more generally
    print('degrees',sorted(len(a) for a in adj),'E',len(E),'zero edges',[E[i] for i in Z],'dy=-dx on',neg,'conductance test boards',positive(m,t,e,y,E))
