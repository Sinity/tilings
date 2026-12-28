"""Rational enclosures in degrees, no floating point or supplied pi digits."""
from fractions import Fraction as Q
from math import factorial as fac

def atan(q):
    s=sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(10))
    return s,s+q**21/21
a,b=atan(Q(1,5))
c,d=atan(Q(1,239))
lo,hi=16*a-4*d,16*b-4*c
assert 3<lo<hi<Q(22,7)

def sine(degrees):
    assert 0<degrees<=81
    def S(x,m):
        return sum((-1)**j*x**(2*j+1)/fac(2*j+1) for j in range(m))
    return S(lo*degrees/180,8),S(hi*degrees/180,9)
q=Q(381,1000)
s=sine(Q('14.8'))[1]
t=sine(49)[0]
assert s<Q(1,2)<t and 2*s*(1-s)<q and 2*t*(1-t)<q
assert 2*sine(Q('29.6'))[0]>sine(81)[1]
assert 4*sine(15)[1]*sine(Q('40.5'))[1]*sine(Q('34.5'))[1]<q
print('All four strict angular tests passed by rational bounds.')
