"""Rebuild Duijvestijn's 112 square from its Bouwkamp code, check it, and print TikZ rectangles."""
rows=[[50,35,27],[8,19],[15,17,11],[6,24],[29,25,9,2],[7,18],[16],[42],[4,37],[33]]
n=112; h=[0]*n; out=[]
for row in rows:
    for s in row:
        m=min(h); x=h.index(m)
        assert x+s<=n and all(h[x+i]==m for i in range(s)), (s,x,m)
        out.append((x,n-m-s,s))
        for i in range(s): h[x+i]=m+s
sides=[s for *_,s in out]
assert set(h)=={n} and len(set(sides))==len(sides)==21 and sum(s*s for s in sides)==n*n
cols=["jade!72","jade!52","clay!38","ink!62","jade!30","ink!38"]
for k,(x,y,s) in enumerate(sorted(out,key=lambda t:-t[2])):
    nb={c for (X,Y,T,c) in done if not(X>x+s or X+T<x or Y>y+s or Y+T<y)} if k else set()
    if not k: done=[]
    c=next(c for c in cols[k%6:]+cols if c not in nb); done.append((x,y,s,c))
    f=max(5.2,min(12,s*.24+3.3))
    lab="" if s<6 else r"\node[text=%s,font=\sffamily\bfseries\fontsize{%.1f}{%.1f}\selectfont] at (%g,%g) {%d};"%("white" if c in("jade!72","ink!62") else "ink",f,f,x+s/2,y+s/2,s)
    print(r"\filldraw[draw=white,fill=%s,line width=.6pt] (%d,%d) rectangle ++(%d,%d);%s"%(c,x,y,s,s,lab))
