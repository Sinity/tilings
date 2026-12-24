"""Independent exact check. usage: verify.py file m...   File: lines '#', board 'W H', then 'x y s'. No code shared with the search."""
import sys
from math import gcd
L=[l.split() for l in open(sys.argv[1]) if l.strip() and l[0]!='#']
W,H=map(int,L[0]); T=[tuple(map(int,l)) for l in L[1:]]
assert all(len(t)==3 and t[2]>0 and t[0]>=0 and t[1]>=0 and t[0]+t[2]<=W and t[1]+t[2]<=H for t in T),'inside'
for i,(x,y,s) in enumerate(T):
    for X,Y,R in T[:i]: assert x+s<=X or X+R<=x or y+s<=Y or Y+R<=y,'overlap'
assert sum(s*s for _,_,s in T)==W*H,'area'
assert len({s for *_,s in T})==len(T),'different sides'
g=0
for *_,s in T: g=gcd(g,s)
assert g==1,'gcd'
print('OK: perfect squared','square' if W==H else 'rectangle',W,H,'tiles',len(T),'gcd 1;',*['nonmultiples of %d: %d (board = %d, %d)'%(m,sum(s%m!=0 for *_,s in T),W%m,H%m) for m in map(int,sys.argv[2:])])
