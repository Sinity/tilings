"""A350417 heights and a slower reference using only the smaller-width bound."""
A=[0,1,2,4,5,7,8,12,12,16,15,20,24,26,25,30,29,35,33,40,40,47,46,61,51,73,56,63,61,71,71,82,82,90,83,96,95,108,99,108,111,127,102,146,144,130,150,150,161,144,160,175,173,186,162,183,179,200,182,202,197,226]
class End(Exception):pass
def witness(w,trace):
    Y=[0]*w
    seen=set()
    for x,s in trace:
        assert 0<=x and 0<s<=w-x and s not in seen and len(set(Y[x:x+s]))==1
        Y[x:x+s]=[Y[x]+s]*s
        seen.add(s)
    return min(Y)
def search(n,bounds,cap,target=0):
    best=0
    chosen=[]
    count=0
    trace=[(0,n)]
    def step(state,unused):
        nonlocal best,chosen,count
        count+=1
        if count>cap:raise End
        low=min(y for y,w in state)
        if low>best:
            chosen=trace[:]
            best=low
            if target and best>=target:raise End
        need=max(target,best+1)
        w0=n+1
        L=len(state)
        for i,(y,w) in enumerate(state):
            if y>=need:continue
            u=state[i-1][0] if i else need
            v=state[i+1][0] if i+1<L else need
            d=min(u,v,need)-y
            if d<=0:continue
            if w<n and bounds[w]<d:return
            if w<w0:
                w0=w
                I=i
        y,w=state[I]
        x=sum(a for h,a in state[:I])
        mask=unused & ((1<<w)-1)
        while mask:
            s=mask.bit_length()
            mask^=1<<(s-1)
            t=y+s
            left=I
            right=I+1
            q=s
            if I and state[I-1][0]==t:
                q+=state[I-1][1]
                left-=1
            if s==w and right<L and state[right][0]==t:
                q+=state[right][1]
                right+=1
            new=state[:left]+((t,q),)
            if s<w:new+=((y,w-s),)
            trace.append((x,s))
            step(new+state[right:],unused^(1<<(s-1)))
            trace.pop()
    try:step(((n,n),),(1<<(n-1))-1)
    except End:pass
    assert witness(n,chosen)==best
    return count,best,chosen,count<=cap
