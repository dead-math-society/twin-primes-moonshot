"""Integer certification for newtest.tex.  Run with Python 3."""
from functools import lru_cache

D = 63000
T = 10**12
a, b, th = D//9, 2*D//7, 4*D//7

def up(x,y):
    return -((-x)//y)

@lru_cache(None)
def lo(m,n):
    # At most 40 scaled units lost in the partial sum by rounding.
    assert n <= m <= 5*n
    p,q = m-n,m+n
    return sum((2*T*p**j)//(j*q**j) for j in range(1,81,2))

def hi(m,n):
    # The tail in scaled units is < 1 since (m-n)/(m+n) <= 2/3.
    assert 2*T*2**81*9 <= 81*3**81*5
    return lo(m,n)+41

# J(s) = integral from 2 to max(2,s-1) of log(v-1) dv/v.
s0=9*th
Jlo=[0]*(s0-D+1)
Jhi=[0]*(s0-D+1)
for j in range(3*D+1,s0-D+1):
    Jlo[j]=Jlo[j-1]+lo(j-2*D-1,D)//(j-D)
    Jhi[j]=Jhi[j-1]+up(hi(j-2*D,D),j-D-1)

U=lo(s0-D,D)+sum(Jlo[j-1]//j for j in range(3*D+1,s0-D+1))
penalty=sum(up(D*(T+Jhi[9*(th-i)]),i*(th-i)) for i in range(a,b))
A=7*U//2-penalty
M=(hi(4,1)+hi(5,1)+1)//2
V=0
for i in range(a,b):
    V+=up(D*hi(D-i-b,b),2*i*(D-i))
W=0
for i in range(b,D//3):
    W+=up(D*hi(D-2*i,i),i*(D-i))
E=up(T*D*(D-3*b-a)**3,36*a*b**3)
print("Scale",T)
print("A lower, M V W E upper",A,M,V,W,E)
print("A - 2E, A - 2E - 4W lower",A-2*E,A-2*E-4*W)
print("gains, in scaled hundredths",100*(A-2*E)-127*(M+V+W),
      100*(A-2*E-M)-229*(V+W),100*(A-2*E-4*W-M)-207*V)
assert A*10000 >= 24150*T
assert M*100000 <= 149787*T and V*100000 <= 35252*T
assert W*100000 <= 4663*T and E*1000000 <= 343*T
assert (A-2*E)*10000 >= 24144*T and (A-2*E-4*W)*10000 >= 22279*T
assert 100*(A-2*E) > 127*(M+V+W)
assert 100*(A-2*E-M) > 229*(V+W)
assert 100*(A-2*E-4*W-M) > 207*V
