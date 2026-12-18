"""Exact inequalities for the fixed-gap almost-prime bounds. Python 3, assertions on."""
from fractions import Fraction as F
from math import comb,factorial
Z=10**12
def top(v):
    return -(-v.numerator//v.denominator)
def volume(k,b,M=320):
    w=1-k*b
    if w<=0:return F(0)
    h=w/M
    base=[top(Z/(b+i*h)) for i in range(M)]
    v=[1]+[0]*(M-1)
    for j in range(k):
        v=[sum(v[i-t]*base[t] for t in range(i+1)) for i in range(M)]
    return h**(k-1)*sum(v[M-r]*sum((-1)**t*comb(k,t)*(r-t)**(k-1) for t in range(r)) for r in range(1,k))/(Z**k*factorial(k-1)*factorial(k))

def log(x):
    assert 1<=x<=4
    z=(x-1)/(x+1)
    y=2*sum(z**i/i for i in range(1,61,2))
    return y,y+2*z**61/(61*(1-z*z))

def Kmax(y,m=2000):
    t=y/m
    acc=0
    for i in range(m):
        z=(i+1)*t/(2+(i+1)*t)
        v=2*sum(z**j/j for j in range(1,21,2))+2*z**21/(21*(1-z*z))
        acc+=top(Z*t*v/(2+i*t))
    return F(acc,Z)

def triple(a,m=3000):
    step=(F(1,3)-a)/m
    ans=0
    for i in range(1,m+1):
        u=a+i*step
        z=(1-3*u)/(1-u)
        ans+=(2*(z+z**3/3+z**5/5+z**7/7)*Z*step/(u*(1-u)))//1
    return F(ans,Z)

for h,k in [(7,3),(8,4)]:
    b=F(1,h)
    loss=4*sum(volume(r,b,512) for r in range(k+1,h))
    lo=4*log(F(h,2)-1)[0]
    hi=4*(1+Kmax(F(h,2)-3))
    print('cutoff, tail cost, lower, upper',h,float(loss),float(lo),float(hi))
    for i in range(265,268):
        E=hi*log(F(1000-i,i))[1]
        O=lo*(1+triple(F(i+1,1000)))-loss
        print(i,float(E),float(O),float((E-O)/(E+O)),float(F('1.16')*O-F('.84')*E))
        assert O>3 and E<5
        assert (E-O)/(E+O)<F('.1313' if h==7 else '-.0019')
        assert F('1.16')*O-F('.84')*E>F('.2174' if h==7 else '1.5190')
        print('margin at .1855',float(F('1.1855')*O-F('.8145')*E))
        assert F('1.1855')*O-F('.8145')*E>F('.4099' if h==7 else '1.7582')
assert F('2.00190886')-F('.02636')/2==F('1.98872886')
