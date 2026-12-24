"""Recover two published square tilings from tablecode and verify all unit cells."""
from math import gcd
def verify(side, sizes, odd):
    assert len(sizes)==len(set(sizes))
    assert gcd(*sizes)==1
    assert sum(s%2 for s in sizes)==odd
    height=[0]*side
    fill=bytearray(side*side)
    coords=[]
    for s in sizes:
        y=min(height)
        x=height.index(y)
        assert x+s<=side and y+s<=side
        assert height[x:x+s]==[y]*s
        coords.append((x,y,s))
        for i in range(x,x+s):
            height[i]+=s
            for j in range(y,y+s):
                fill[j*side+i]+=1
    assert min(fill)==max(fill)==1
    print(side,odd,len(fill),coords)
verify(110,[60,50,23,27,24,22,14,7,16,8,6,12,15,13,2,28,26,4,21,3,18,17],8)
verify(139,[80,59,21,38,26,19,15,14,27,1,13,16,18,20,7,12,33,32,8,28,24,2,22],9)
