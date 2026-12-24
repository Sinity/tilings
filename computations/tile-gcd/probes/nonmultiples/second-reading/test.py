"""python3 test.py random SEED N | file PATH m.. | rects PICKLE CANDDIR"""
import sys,random,pickle
from math import gcd
from collections import Counter
from reduce import *
def squares_to(ts,m): return [[x,y,s,s,s%m!=0] for x,y,s in ts]
def check(tiles,W,H,m,perfect):
    shrink=W%m==0
    ts,w,h=reduce(tiles,m,shrink);k,E,bd,low,simple,md=stats(ts,w,h,m,shrink)
    assert low>=2 and E<=bd,(k,E,bd,low)
    dadj,dy=graph(T(ts),h,w,m,shrink) if False else (None,None)
    if perfect:
        assert simple and md>=3
        # dual: transposed tiling; crossings are resolved the other way there, so only use it without crossings
    return ts,w,h,k,E,bd
def pieces_congruent(tiles,m):
    """the claim in the text: tiles of one edge-connected piece of multiples have congruent corners"""
    M=[t for t in tiles if not t[4]];n=len(M);par=list(range(n))
    def f(a):
        while par[a]!=a:a=par[a]
        return a
    for i,a in enumerate(M):
        for j,b in enumerate(M[:i]):
            ox=min(a[0]+a[2],b[0]+b[2])-max(a[0],b[0]);oy=min(a[1]+a[3],b[1]+b[3])-max(a[1],b[1])
            if (ox==0 and oy>0) or (oy==0 and ox>0): par[f(i)]=f(j)
    res={}
    for i,a in enumerate(M): res.setdefault(f(i),set()).add((a[0]%m,a[1]%m))
    return all(len(v)==1 for v in res.values())
if __name__=='__main__':
    if sys.argv[1]=='file':
        L=[l.split() for l in open(sys.argv[2]) if l.strip() and l[0]!='#'];W,H=map(int,L[0]);sq=[tuple(map(int,l)) for l in L[1:]]
        for m in map(int,sys.argv[3:]):
            tl=squares_to(sq,m);ts,w,h,k,E,bd=check(tl,W,H,m,True)
            print('m',m,'k',k,'edges',E,'bound',bd,'V',len(graph(ts,w,h,m,W%m==0)[0]),'pieces of multiples have congruent corners:',pieces_congruent(tl,m))
            pickle.dump(code(*graph(ts,w,h,m,W%m==0),m),open('/dev/null','wb'))
            print(' ',sorted(t[2] for t in ts if t[4]),'board',w,h)
    if sys.argv[1]=='random':
        R=random.Random(int(sys.argv[2]));c=Counter();tight=0
        for _ in range(int(sys.argv[3])):
            m=R.choice([2,3,4,5,6,8,9]);W=R.randint(2,16);H=R.randint(2,16)
            if R.random()<.6: W=max(m,W//m*m);H=max(m,H//m*m)
            elif (W-H)%m or W%m==0: H=W if W%m else W+1;W=H
            occ=[[0]*W for _ in range(H)];tl=[]
            for y in range(H):
                for x in range(W):
                    if occ[y][x]: continue
                    s=1
                    while x+s<W and y+s<H and not occ[y][x+s]: s+=1
                    o=[z for z in range(1,s+1) if z%m==0]
                    z=R.choice(o) if o and R.random()<.6 else R.randint(1,s)
                    for a in range(y,y+z):
                        for b in range(x,x+z): occ[a][b]=1
                    tl.append([x,y,z,z,z%m!=0])
            k=sum(t[4] for t in tl)
            if k==0 or k==len(tl): c['trivial']+=1;continue
            r=check(tl,W,H,m,False);c['tested, m | board' if W%m==0 else 'tested, not']+=1;tight+=r[4]==r[5]
            if not pieces_congruent(tl,m): c['pieces NOT congruent']+=1
        print(dict(c),'bound attained',tight)
    if sys.argv[1]=='rects':
        cat=pickle.load(open(sys.argv[2],'rb'));need={};c=Counter()
        for W,H,sq in cat:
            for m in(2,3,4,5,7):
                if W%m or H%m: continue
                tl=squares_to(sq,m)
                if all(t[4] for t in tl): c[m,'all S']+=1
                ts,w,h,k,E,bd=check(tl,W,H,m,True);adj,y=graph(ts,w,h,m,True)
                g=0
                V=len(adj);F=E+2-V
                if V>F: adj,y=graph(T(ts),h,w,m,True);V=len(adj)
                if V+F-2!=sum(map(len,adj))//2 or V>E+2-V: c[m,'crossing, dual skipped']+=1;continue
                need.setdefault((m,E),{})[code(adj,y,m)]=(W,H,k);c[m,'reduced' if E<len(sq)+1 else 'unchanged']+=1
                if not pieces_congruent(tl,m): c[m,'pieces NOT congruent']+=1
        print(sorted(c.items(),key=str))
        for (m,E),d in sorted(need.items()):
            try: f=open('%s/raw.%d.%d'%(sys.argv[3],m,E))
            except OSError: print('m',m,'edges',E,len(d),'skeletons, no search output');continue
            have=set();ln=0
            for l in f:
                h_,y,a=l.strip().split('|')
                if h_[0]!='A': continue
                ad=[list(map(int,s.split(','))) for s in a.split()];y=list(map(int,y.split()))[:len(ad)];ln+=1
                have.add(code([[(v,'Z' if y[u]==y[v] else 'S') for v in r] for u,r in enumerate(ad)],y,m))
            miss=[v for q,v in d.items() if q not in have]
            print('m',m,'edges',E,'skeletons from perfect rectangles',len(d),'search list',len(have),'missing',len(miss),miss[:3])
