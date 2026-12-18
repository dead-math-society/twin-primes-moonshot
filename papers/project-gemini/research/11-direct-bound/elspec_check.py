"""Rational bounds for the smooth divisor obstruction. Python assertions required."""
from fractions import Fraction as F
from math import factorial

# 3.14159 < pi < 3.14160 by Machin's formula.
def atan(n):
    s=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(10))
    return s,s+F(1,21*n**21)
a,b=atan(5)
c,d=atan(239)
p,q=F('3.14159'),F('3.14160')
assert p<16*a-4*d<16*b-4*c<q
def K(t):
    return sum(t**(2*j)/factorial(2*j+1) for j in range(15))
kmin,kmax=F('3.6760'),F('3.6762')
assert kmin<K(p)<K(q)+2*q**30/factorial(31)<kmax
assert 4*q**100/factorial(102)<F(1,10**110)

# Table of log(i/M) enclosures by the midpoint and trapezoid rules.
M,Z=10000,10**15
L=[0]*(M+1)
U=L.copy()
for i in range(M-1,0,-1):
    L[i]=L[i+1]-((2*i+1)*Z+2*i*(i+1)-1)//(2*i*(i+1))
    U[i]=U[i+1]-((2*Z)//(2*i+1))

def sine(v):
    assert 0<=v<=6*Z
    s=sum((-1)**j*(v**(2*j+1)//(Z**(2*j)*factorial(2*j+1))) for j in range(16))
    return s
assert F(6**32,factorial(32))+F(16,Z)<F(1,10**9)

def mark(i,a,b,c,d):
    # coefficient of h(u) when u is in (a,b), and one of the two
    # negative logarithms when u is the sum of the two coordinates.
    lo=hi=0
    if a<=i<b:
        lo=L[d]+L[M-i-c]-U[c]-U[M-i-d]
        hi=U[d]+U[M-i-1-c]-L[c]-L[M-i-1-d]
    if a+c<=i<b+d:
        lo-=max(0,U[min(b,i+1-c)]-L[max(a,i-d)])
        hi-=max(0,L[min(b,i-c)]-U[max(a,i+1-d)])
    return lo,hi

a,b,c,d,e=600,1600,1600,3400,60
x,y,z=map(F,('.365','.29','.12'))
r=2-x-y
assert x*kmax<r and 2*r==F('2.69') and 2*x+y+z==F('1.14')
maxsize=0
for i in range(e,M//2):
    vl=L[M-i-1]-U[i+1]
    vh=U[M-i]-L[i]
    assert vl<=vh
    s=sine(vh)
    err=Z//10**9+(vh-vl)
    sl,sh=F(max(-Z,s-err),Z),F(min(Z,s+err),Z)
    l,u=mark(i,a,b,c,d)
    ll,uu=mark(i,c,d,a,b)
    assert l<=u and ll<=uu
    H=U[min(M//2,M-i-e)]-L[max(e,M//2-i-1)]
    high=x*max(kmin*sh,kmax*sh)+y*H/Z-z*(l+ll)/Z
    low=x*min(kmin*sl,kmax*sl)-z*(u+uu)/Z
    maxsize=max(maxsize,high,-low)
assert maxsize<r
cut=F(e,M)
C=p*p/6-4*cut/((1-2*cut)*(1-cut))
value=2+x*(kmin-2)+y*(C-1)-r*F(1,10**110)
assert value>F('2.7916')
print("weight upper enclosure",float(maxsize),"limit",float(r))
print("lower enclosure for certificate cost",float(value))
