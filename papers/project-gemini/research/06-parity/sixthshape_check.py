"""Rational checks of the numerical inequalities in sixthshape.tex."""
from math import factorial
from fractions import Fraction as Q


def exp_bounds(x):
    """Taylor polynomial and a geometric majorant of the omitted tail."""
    assert 0 <= x <= 30
    term = total = Q(1)
    for n in range(1, 161):
        term *= x / n
        total += term
    return total, total + term * x / (161 - x)


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


s = Q('1.49')
p = Q('3.14')  # lower bound on pi
P = Q(22, 7)   # upper bound on pi
assert hi(6*s) < 8000
assert (4*s)**59 < factorial(59)
assert (20*s)**59 < factorial(59) * lo(14*s)
assert P - p**3/18 + P**5/600 < 2
assert lo(Q('1.1')) > 3
assert Q('0.25') + Q('1.1') + 4/p + Q(16,39) < Q('3.1')
assert hi(2*Q('3.1')*s) < 36*2*p*59
H, R = Q('1.74'), Q('7.15')
assert H**2 > 4*s/(2*s-1)
assert R**2 > 1 + 1/(3-2*s)
assert 2*H**2*R**2 < 19**2
assert (4*H*(1+1/(2-s)) + 4*s*R*(2*H+2*(1+1/s))/Q('1.41'))**2 < 2*p*100**2
assert Q('1.41')**2 < 2
D0, D1 = Q('3.91'), Q('3.9121')
assert hi(D0) < 50 < lo(D1)
assert 2*s*D1 < Q('11.66')
assert Q('11.66')*3 < 44
for u, bound in [(Q('11.66'), 700000), (Q('5.83'), 2100)]:
    assert 6*hi(u) + 12000*u**43/factorial(43) < bound
err = 2*s**(-102)/(p*(1-s**(-2))) * (19*700000/D0**2+2*2100/D0)
assert err < Q('2.19e-12')
assert err + Q('1e-20') < Q('2.2e-12')
print("Error upper bound including constant bias", float(err+Q('1e-20')))
