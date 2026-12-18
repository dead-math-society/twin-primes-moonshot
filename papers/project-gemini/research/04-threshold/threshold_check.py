"""Finite checks for the constants and the two algebraic identities.
Run with Python 3. No analytic estimates are certified by these tests.
"""
from fractions import Fraction as F
from math import factorial,prod
from itertools import combinations
p=[n for n in range(3,102) if all(n%k for k in range(2,n))]
assert prod(1-F(1,(q-1)**2) for q in p)*F(99,100)>F(65,100)
assert F(396,10)*F(8,9)**50+F(1,10**20)<F('0.10967')
assert F(15)/(32*F('.65'))+1+F('.10967')<F('1.86')
assert F('4.25')**2/2>9
# Interpolation coefficients for one small example.
nodes=(2,4,7,11,15,19)
t=10
g={0:F(1)}
for i in nodes:
    g[i]=-prod(F(j,j-i) for j in nodes if i!=j)*F(factorial(i),t**i)
assert max(map(abs,g.values()))==1
for h in range(len(nodes)):
    assert sum(c*F(t**(j-h),factorial(j-h)) for j,c in g.items() if j>=h)==0
# Truncated orthogonal polynomial and tail. All 2^5 Boolean inputs.
ps=p[:5]
b={q:F(1,q-1) for q in ps}
sets=[set(C) for j in range(len(ps)+1) for C in combinations(ps,j)]
for k in range(1,6):
    avg=0
    V=prod(1-v for v in b.values())
    G=sum(prod(b[q]/(1-b[q]) for q in S) for S in sets if len(S)<=k)
    for T in sets:
        a=[prod((b[q]-(q in T))/(1-b[q]) for q in S) for S in sets]
        H=sum(v for S,v in zip(sets,a) if len(S)<=k)/G
        D=sum(v for S,v in zip(sets,a) if len(S)>k)
        J=int(not T)
        assert G**2*(H**2-J)==D**2-(1/V-G)**2*J
        avg+=H**2*prod(b[q] if q in T else 1-b[q] for q in ps)
    assert avg==1/G
print('Threshold constants, interpolation and Boolean examples passed.')
