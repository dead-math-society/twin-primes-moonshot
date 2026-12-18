"""Rational upper bounds in fourthlinear.tex, Python 3 standard library."""
from fractions import Fraction as Q
from math import factorial
def atan_inv(d,n):
    return sum(Q((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n))
pl=Q('3.14159')
assert pl<16*atan_inv(5,8)-4*atan_inv(239,5)
assert 16*atan_inv(5,9)-4*atan_inv(239,4)<Q(22,7)
def exp_lo(t,n=50):
    return sum(t**k/factorial(k) for k in range(n+1))
assert exp_lo(Q('4.60518'))>100
assert sum(Q(1,i) for i in range(1,101))-Q('4.60518')-Q(1,200)>Q('.577')
assert Q('.563')*exp_lo(Q('.576'))>1
assert exp_lo(Q(7))>1001 and exp_lo(Q(16))>4000001
assert Q('1.41422')**2>2 and Q('1.732')**2<3<Q('1.73206')**2
assert Q(4000001,4000000)**2<Q('1.000001')
assert Q('.563')**3<Q('.4225')**2
assert Q('10.5')**59/factorial(59)*Q(3,2)<Q('.0001')
assert 120*Q(12)**60/factorial(59)<Q('.0001')
# Upper bound on the Fourier integral, now with a longer range.
from math import isqrt
P=10**10
def root(x):
    return Q(isqrt(x.numerator*P*P//x.denominator),P)
def down(x):
    return Q(int(x*P),P)
def up(x):
    return down(x)+1/Q(P)
M=6000
def bounds(z,n):
    p=[Q((-1)**(i+1)*2**(2*i-1),factorial(2*i))*z**(2*i-2)
       for i in range(1,n+1)]
    return (up(sum(p[:-1])),up(sum(h/(2*i+1) for i,h in enumerate(p[:-1]))),
            down(4*z*z*sum(h/(2*i+2) for i,h in enumerate(p))))
def R(z):
    a=up(1/(1+Q('.7499')*z/16384))
    for j in range(14):
        a=up(a*a)
    return a
acc=0
for i in range(M):
    z=Q(3*i*i,M*M)
    u,v,f=bounds(z,12)
    assert min(u,v,f)>=0
    acc+=up(32*9*Q('1.73206')*Q((i+1)**5-i**5,5*M**5)*u*v*R(f))
print('0 to 3',float(acc))
for i in range(300,1200):
    z=Q(i,100)
    u,v,f=bounds(z,50)
    assert min(u,v,f)>=0
    acc+=up(8*Q(22,7)*min(1,z*z*u+Q(1,100))*R(f)/(z*root(z)*100))
T=acc+8*Q(22,7)*Q(25,24)/root(Q(12))*R(bounds(Q(12),50)[2])
print('integral upper',float(T))
# Support losses from one and two dominant coordinates.
n=5200
c=0
for i in range(n):
    x=Q(i,n)
    y=Q(i+1,n)
    c+=down(root(x/(1+y)**3)*(1-((1+y)/2)**3))/n
n=400
d=0
for i in range(n):
    x=Q(i,n)
    for j in range(n):
        y=Q(j,n)
        d+=down(root(x*y*(1+y+x*y)**3)/8*max(0,(1+Q((i+1)*(j+1),n*n))**-3-(1+y)**-3))/(n*n)
print('support integrals',float(c),float(d))
assert c>Q('.178') and d>Q('.024')
assert exp_lo(Q(18))>64000001 and 120*Q('13.5')**60/factorial(59)<Q('.0001')
harm=sum(Q(1,i) for i in range(1,1001))
assert exp_lo(Q('6.9077553'))>1000
assert exp_lo(Q('6.9077552'))+7**51*Q(2)/factorial(51)<1000
assert Q('.57721')<harm-Q('6.9077553')-Q(1,2000)
assert harm-Q('6.9077552')-Q(1,2002)<Q('.57722')
assert Q('.56145')*(exp_lo(Q('.57722'))+Q(1)/factorial(50))<1
assert Q('.56148')*exp_lo(Q('.57720'))>1
assert Q('.99998')*(root(Q('.56145')**3)-Q('.00002'))>Q('.4205')
assert Q('.56148')**3<Q('.42078')**2
assert exp_lo(Q(12))>100001 and Q(18)**57/factorial(57)*Q(3,2)<Q('.00002')
a=Q('.4208')-Q(8,7)*Q('.4205')*(Q('.178')*Q(3,2)+Q('.024')*Q(9,4))
print('a',float(a))
const=7/(3*pl)*a*(Q('1.41422')/pl*T*Q('1.000001')+Q('.0001'))
print('I coefficient squared upper',float(const),float(const)**.5)
print('final',18*float(const)**.5*(8/9)**50)
assert exp_lo(Q(25),100)>40000000001
assert 120*(Q(12)**60+Q('18.75')**60/exp_lo(Q(12)))/factorial(59)<Q('.0001')
assert T<Q('4.049')
assert const<Q('.6015')**2
assert 4*Q(22,7)**60/factorial(62)/(1-Q(22,7)/63)<Q(1,10**20)
for k,target in [(100,'.02999'),(144,'.00225')]:
    v=18*Q('.6015')*Q(8,9)**(k//2)+Q(1,10**20)
    print(k,float(v))
    assert v<Q(target)
