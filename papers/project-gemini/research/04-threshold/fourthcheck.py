"""Integer interval certificate for fourthcross.tex; Python 3, no dependencies."""
from functools import lru_cache
from fractions import Fraction as Q

D = 63000
T = 10**12
a,b = D//9, 11*D//30

def up(m,n):
    return -((-m)//n)

@lru_cache(None)
def lo(m,n):
    assert n<=m<=5*n
    p,q = m-n,m+n
    return sum((2*T*p**j)//(j*q**j) for j in range(1,81,2))

def hi(m,n):
    assert 2*T*2**81*9<=81*3**81*5
    return lo(m,n)+41

V=sum(up(D*hi(D-i-b,b),2*i*(D-i)) for i in range(a,D-2*b))

for th in (4*D//7, 14*D//25):
    s=9*th
    # Supply J values up to s−1
    jl=[0]*(s-D+1)
    jh=[0]*(s-D+1)
    for i in range(3*D+1,s-D+1):
        jl[i]=jl[i-1]+lo(i-2*D-1,D)//(i-D)
        jh[i]=jh[i-1]+up(hi(i-2*D,D),i-D-1)
    U=lo(s-D,D)+sum(jl[i-1]//i for i in range(3*D+1,s-D+1))
    gain=(2*D*U)//th
    loss=0
    for i in range(a,b):
        lev=th if i<th//2 else D//2
        # Bound each factor separately, including the reciprocal lev−u
        loss+=up(D*(T+jh[9*(lev-i)]),i*(lev-i-1))
    print("Scale, theta, lower A, upper V, lower A−8V",T,Q(th,D),gain-loss,V,gain-loss-8*V)
    if th==4*D//7:
        assert 10000*(gain-loss-8*V)>836*T
    else:
        assert 10000*(gain-loss-8*V)>101*T

z = Q(100,101)
w=[Q(1),Q(1,2)]
from math import comb
for m in range(2,9):
    w.append(z*(2*w[-1]-w[-2]))
    assert 1-Q(m,2) <= w[m] <= min(0, 1-Q(m,2)+Q(comb(m,3),200))
loss=Q(1,2)*Q(hi(88,19),T)/(Q(47,10)*Q(37,10)*Q(27,10)*Q(17,10))
loss+=Q(1,200)*(1+Q(9,6)*Q(hi(33,10),T)**3)
print("Model upper (rounded upward to 6 decimals)",up(loss.numerator*10**6,loss.denominator))
assert loss<Q(28,1000)
