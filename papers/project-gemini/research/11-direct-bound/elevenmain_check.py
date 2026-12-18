"""Rational verification. Constants from the preceding volumes are separate inputs."""
from fractions import Fraction as F

def logup(x):
    assert 1<=x<=4
    z=(x-1)/(x+1)
    return 2*(sum(z**k/k for k in range(1,81,2))+z**81/(81*(1-z*z)))

def mass(a,M=40000):
    step=(F(1,3)-a)/M
    y=0
    for i in range(M):
        u=a+i*step
        z=(1-3*u)/(1-u)
        v=2*(sum(z**k/k for k in range(1,15,2))+z**15/(15*(1-z*z)))
        y+=-((-10**14*step*v/(u*(1-u)))//1)
    return logup((1-a)/a)+F(y,10**14)

a=F('.276')
lower=F('1.14074')-2*logup(3*a/(2-5*a))
total=mass(a)
print('Rough composite integral, lower',float(total),float(lower))
assert total<F('1.032414') and lower>F('.562152')
H=F('3.72739')-F('.59439')
C=H*F('1.032414')+F('.11288')
U=F('2.00190886')-F('.562152')+C
print('Correction, direct bound',float(C),float(U))
assert C<F('3.34744') and U<F('4.7872')
semi=F(20,3)*logup(F(5,4))+2*H*logup(F(8,5))+F('.11288')
print('Weighted semiprime row',float(semi))
assert semi<F('4.54555')
a=F('.266')
V=F('2.110')+4*logup(a/(F('.5')-a))+4*mass(a)
print('Classical inputs',float(V))
assert V<F('7.0612')
W=F('2.00190886')+F(20,9)*logup(F(5,4))
print('Conditional on level .9', float(W))
assert W<F('2.497784')
