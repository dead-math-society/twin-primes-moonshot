"""Outward rational checks for Theorem 2 of absolute.tex."""
from fractions import Fraction as Q
from math import factorial
def D(j,c):
    return 1+2*c/j+c*c/(j*(j-1))
C2=32*Q(1415,1000)/(3*Q(314,100))*Q(8,9)*D(60,Q(3,2))*D(60,Q(3,4))
assert C2 < Q(22,10)**2
model=4*Q(22,7)**60/factorial(62)/(1-Q(22,7)/63)
assert model < Q(1,10**20)
for k,target in [(80,Q(357,1000)),(100,Q(110,1000)),(120,Q(34,1000)),(144,Q(9,1000)),(160,Q(4,1000))]:
    b=Q(396,10)*Q(8,9)**(k//2)+Q(1,10**20)
    assert b<target
    print(k, float(b), '<',target)
