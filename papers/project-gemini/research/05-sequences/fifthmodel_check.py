"""Rational comparisons for fifthmodel.tex. No analytic estimates are certified."""
from fractions import Fraction as F
from math import factorial
p=F(22,7)
def loglower(x):
    z=(x-1)/(x+1)
    return sum(2*z**k/k for k in range(1,81,2))
assert 4/p*(20*loglower(F(10))-1)>57
gain=F(4*57**98,10**60*factorial(98))
assert gain>F(505,10**44)
deficit=4*p**100/factorial(102)/(1-p/103)
assert deficit<F(1,10**108)
assert gain-10**60*deficit>F(5,10**42)
assert F('.2')*F('.99')**12>F('.15')
assert (1+F(5*10**6,10**26))**9<2
total=0
for k in (1,3):
    for l in (1,3):
        total+=factorial(k+l)*2*125**(k+l-2)*(F('.503')/k)**k*(F('.503')/l)**l
assert total<10**8
assert F('.016')<F(1,60)
print('gain lower',float(gain),'deficit upper',float(deficit),'amplitude upper',float(total/10**8))
assert deficit < 5*F(1,10**19)*F(1,10**60)*F(1,10**5)*F('.6')**100
assert p*p/2*F('1.01')**3/103<1
assert p<sum(F(3,2)**j/factorial(j) for j in range(5))
assert 2*1000*100*F(27,10)**49>10**20
