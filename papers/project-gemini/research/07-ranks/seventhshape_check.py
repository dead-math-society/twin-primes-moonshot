from fractions import Fraction as Q
from math import factorial as fact


def exp_bounds(x):
    x = Q(x)
    assert 0 <= x <= 65
    term = total = Q(1)
    for n in range(1, 221):
        term *= x / n
        total += term
    return total, total + term * x / (221 - x)


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


p = Q('3.14')
P = Q(22,7)
s = Q('1.96')
b = Q('.943')
assert b**2 > Q(8,9)
assert Q('1.4')**2 > Q(5,4)**3
assert 32/(3*p)*(hi(3)/2+Q(9,4)) < 49
assert P - p**3/18 + P**5/600 < 2
assert lo(Q('1.1')) > 3
a = Q('2.63')
assert Q('.25')+Q('1.1')+4/p<a
assert a**2+16<Q('4.8')**2
for j, y, C in [(21,Q('8.5'),100),(34,Q(16),35)]:
    assert j*y > s*(y*y+16)
    assert s*Q('4.8')<j
    assert (s*Q('4.8'))**j < C*fact(j)
    assert hi(2*s*(a+8/y)) < C*C*2*p*j
assert (1 + (3+4*s)*2*s/(s-1))/(2*p) < Q('7.3')
assert 2*P**100/fact(102)/(1-P**2/(103*104)) < Q('1e-110')
# Reciprocal cutoff, h, tilt, upper D and E, common constant and result
data = [
    (100,38,28,'3.92','0.99',35,'1e-19'),
    (1000,53,13,'6.22','3.79',35,'9e-17'),
    (10000,63,9,'8.52','6.45',35,'8e-14'),
    (20000,65,8,'9.22','7.26',35,'7e-13'),
    (100000,70,7,'10.82','9',100,'2e-10'),
    (1000000,76,6,'13.13','11.46',100,'1.8e-7'),
    (10000000,79,5,'15.43','13.94',100,'1.6e-4')
]

for n,h,r,D,E,C,bound in data:
    delta,D,E=Q(1,n),Q(D),Q(E)
    assert 103-h>= (35 if C==35 else 22)
    assert 2*lo(D)*delta > 1
    assert r*delta*lo(E+Q('.57')-r*delta) > 1
    assert 2*E < b*(h+1)
    main=2*Q('7.3')*C*delta*hi(2*s*D)/(p*s**102*(1-s**-2))*(52+4*s*(26*(1+D)+625))
    A=Q('1.4')*r/(1-1/lo(Q(r,4)))
    def B(k):
        return (2*E)**k/fact(k)
    tail=3*hi(r)/E*(B(102)/(1-2*E/103)+2*E*B(101)/(1-2*E/102)
         +7*delta*A*b**(102-h)*B(h)/((1-b)*(1-2*E/(b*(h+1)))))
    print(n,h,float(main),float(tail),float(main+tail))
    assert main+tail+Q('1e-110') < Q(bound)
