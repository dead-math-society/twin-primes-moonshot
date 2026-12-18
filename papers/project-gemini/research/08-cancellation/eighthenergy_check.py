"""Certified upper bounds for the Fourier mass and the transfer errors.
Use Python 3, no -O. The source of the Spitzer recurrence is seventhwalk.py.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from seventhwalk import moments, Q as scale

pi=F('3.14159265')
rt=F('1.41421357')
assert rt**2>2
# Integrated bound for the limiting Fourier mass.
N=8192
W=10**26
S=10**22
def up(a,b): return (a+b-1)//b
def sincos(x):
    return [W*sum((-1)**j*x**(2*j+k)/factorial(2*j+k) for j in range(4))//1
            for k in (1,0)]
def exponential(f):
    m=2**30
    a=up(m*S*S,m*S+f)
    for _ in range(30): a=up(a*a,S)
    return a
sn,cs=sincos(F(1,2*N))
a,b=sincos(F(1,N))
assert W<N**8
loJ=hiJ=hiH=0
ans=0
for i in range(64*N):
    assert max(abs(sn),abs(cs))<=2*W
    # Exact z = n/(2N), U(z) enclosed below and above at scale S.
    n=2*i+1
    eps=4+16*i
    u0=(max(0,abs(sn)-eps)*2*N)**2*S//(n*W)**2
    u1=min(S,up(((abs(sn)+eps)*2*N)**2*S,(n*W)**2))
    if i>0:
        # H,J to the midpoint, with 44/N^2 and 12/N^2 allowances.
        h=hiH+up(2*u1,N)+up(12*S,N*N)
        j0=max(0,loJ+n*u0//(N*N)-up(44*S,N*N))
        j1=hiJ+up(n*u1,N*N)+up(44*S,N*N)
        # Upper bound for 4 sqrt(z) U(z) (H(z) + J(z)/(5z)) exp(-3J(z)/4).
        x=isqrt(n*S*S//(2*N))+1
        term=up(4*x*u1*(h+up(2*N*j1,5*n)), S*S)
        ans+=up(term*exponential((3*j0)//4),S)
    hiH+=up(4*u1,N)
    hiJ+=up(2*n*u1,N*N)
    loJ+=2*n*u0//(N*N)
    sn,cs=(b*sn+a*cs)//W,(b*cs-a*sn)//W
def elow(x): return sum(x**j/factorial(j) for j in range(24))
assert elow(F('4.9'))>128
assert F('2.8284')**2<8
assert F('.154')*F('2.8284')*elow(F('1.5')*(F('.57721')-F(1,64)))>1
assert 2*(F('.58')+F('4.9')+F(1,64))<64*F('.18')
assert F(44,7)+F('.18')/5<F('6.33')
tail=F('6.33')*F('.154')*F(33,32)/64**2
quad=F(ans,S*N)+F(8,N*N*isqrt(N))+F(7000,24*N*N)
mass=rt/pi*(tail+quad)
print('mass',float(mass),'quadrature',float(quad),'tail',float(tail),flush=True)
assert mass<F('1.976832')

low,high=moments(False),moments(True)
assert all(low[i]-high[i+1]>high[i+1]-low[i+2] for i in range(36,160))
r,v=F(3,5),F(3,7)
assert F('.53034')**2>F(9,32)
c=F('1.976832')
term1=term2=F(0)
for m in range(10,64):
    i=max(36,99-m)
    delta=F(high[i]-low[i+1],scale)
    D=sum(F('.53034')**a*m*(m+1)*v**(m-a)/((m-a)*(m-a+1)) for a in range(m-9))
    term1+=2*c*delta*r**m
    term2+=F('.6')*F('1.2')*F('16.14')*min(4*delta*D,v**m)
term1+=2*c*r**64/(1-r)
term2+=F('.6')*F('1.2')*F('16.14')*v**64/(1-v)
assert F('1.2')*F('.25')*F('16.14')*v**64/(1-v)<F(1,10**20)
u=F('.655')
assert u*u>v
early=F('1.2')*(F(4,3)*F('6.53')*r**65/(1-r)+65*u**64/(1-u)+40*r**36)
print('errors',float(term1),float(term2),float(early))
assert term1<F('.0000663') and term2<F('.0000501') and early<F('.0000005')
assert term1+term2+early+F(1,10**20)<F('.000117')
res=c*F('.18369827')+F('.000117')
print('mean upper bound',float(res))
assert res<F('.363258')
