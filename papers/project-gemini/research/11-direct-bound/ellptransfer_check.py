"""Exact checks for ellptransfer.tex. Python 3, assertions enabled."""
from fractions import Fraction as F
from math import factorial

def log_bounds(t):
    y=(t-1)/(t+1)
    assert 0<=y<F(1,2)
    p=2*sum(y**j/j for j in range(1,20,2))
    return p,p+2*y**21/(21*(1-y*y))

def verify(c,d,target):
    a=1-2*c
    assert c+d<1 and d>F(1,2)
    assert log_bounds(c/a)[1]+1-c<F(8,5)
    n=10000
    step=(c-a)/n
    z=10**14
    total=0
    for j in range(n):
        l=a+j*step
        u=l+step
        total+=int(z*F(4,3)*step*log_bounds(c/(1-l-c))[0]/(u*(1-u)))
    print('C, D and lower gain',float(c),float(d),float(F(total,z)))
    assert F(total,z)>target+F(1,10**70)

if __name__=='__main__':
    assert 8*6**101*10**70<factorial(101)
    verify(F('.4102'),F('.5897'),F('.5003'))
    verify(F('.423'),F('.5769'),F('.6933'))
