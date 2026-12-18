"""Rational certificates for tenthshifts.tex, using only the standard library."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product

def log_bounds(x):
    y = (x-1)/(x+1)
    assert 0 <= y <= F(1,2)
    s = sum(2*y**j/j for j in range(1,42,2))
    return s, s+2*y**43/(43*(1-y*y))

def b(a): return log_bounds((1-a)/a)[1]

def c(a):
    # Integral over the ordered triple, using the first 9 positive terms.
    d = 1-3*a
    def moment(j):
        res = F()
        for r in product(range(j+1), repeat=3):
            k = sum(r)
            coef = 1
            for i in r: coef *= comb(j,i)*factorial(i)
            res += coef*a**(3*j-k)*d**(k+2)/(6*factorial(k+2))
        return res
    moments = [moment(j) for j in range(9)]
    return 27*sum(comb(k,j)*(-27)**j*moments[j]
                  for k in range(9) for j in range(k+1))

l, m, r, t = map(F, ('.260','.266','.2675','.272'))
assert log_bounds((1-2*l)/l)[1] < F('.62')
assert b(l)<F('1.046')
assert (1+F('.0309'))*b(l)<(1-F('.0309'))*(1+c(l))
assert (1+F('.015'))*b(l)<(1-F('.015'))*(1+c(t))
for z, tau in [('.15','.226'),('.03','.014')]:
    z,tau=F(z),F(tau)
    assert (1-z)*b(l)<(1+z)*(1-tau)
z = F('.161')
for a, v in [(m,'.4192'),(r,'.4206')]:
    assert (1+z)*(1+c(a))-(1-z)*b(a)>F(v)
assert F('.02636')/2 == F('.01318')
print('All rational checks passed.')
