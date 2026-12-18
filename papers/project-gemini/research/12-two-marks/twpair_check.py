"""Rational enclosures of exact minima for the paired square problem."""
from fractions import Fraction as F

def optimum(a):
    b=F(1,2)-a
    assert F(1,4)<=a<=F(1,2)
    t=(1-b)/(1-a)
    z=(t-1)/(t+1)
    assert 0<=z<=F(1,3)
    lo=2*sum(z**k/k for k in range(1,33,2))
    hi=lo+2*z**33/(33*(1-z**2))
    den=(1-3*a)/(3*(1-a))
    assert den+F(8,9)*lo>0
    return 1+1/(den+F(8,9)*hi),1+1/(den+F(8,9)*lo)

assert optimum(F(1,4))==(10,10)
for a,value in [('.3125','6.59298036'),('.4','5.01119414'),('.425','4.79970173'),
                ('.5','4.53609922935')]:
    x,y=optimum(F(a))
    assert F(value)<x<=y<F(value)+F(1,10**len(value.split('.')[1]))
    print('Support, optimum',a,float(x),float(y))
T=F('4.7872')-F('.00190886')
assert optimum(F('.427066'))[0]>T
assert optimum(F('.427067'))[1]<T
