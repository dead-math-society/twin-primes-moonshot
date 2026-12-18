"""Rational checks for the variable sieve levels in eighthlevels.tex."""
from fractions import Fraction as Q
from math import factorial
def exp_upper(x):
    x=Q(x)
    if x<0:
        return 1/sum((-x)**i/factorial(i) for i in range(81))
    return sum(x**i/factorial(i) for i in range(81))+x**81/factorial(81)/(1-x/82)
def log_lower(t):
    y=(t-1)/(t+1)
    assert 0<=y<=Q(1,2)
    return sum(2*y**i/i for i in range(1,40,2))
eta=Q('.001')/34000
theta=Q('24.001')/34000
assert 0<theta<Q(1,42) and 0<eta<(1-42*theta)/4
assert Q('.099')<min(Q('.1')-7*theta/5-eta,Q('.5')-19*theta-eta)
assert Q('.01')+Q('.003')<Q('.02')
assert Q(2)/(Q(5,8)-Q(1,34000))<Q('3.201')
assert 2*Q('48.02')/34000<Q('.099') and Q('.5')-(16+Q('32.02'))/34000>Q('.48')
assert Q('.5')-Q(16,34000)>Q('.49')
R=[Q(1)]*65
for n in range(65,513):
    R.append(sum(R[-64:])/n)
assert 2*R[192]/Q('.48')+R[512]/Q('.49') < Q('.24')
assert Q('.5')-Q('48.02')/34000>Q('.498')>5*Q('.099')
assert Q('.36')*(R[256]/Q('.498')+R[512]/Q('.49'))<Q('.0045')
ein2=sum(Q(2**i,i*factorial(i)) for i in range(1,50))
ein2+=Q(2**50,50*factorial(50))/(1-Q(2,51))
assert ein2 < Q('3.685')
eps=Q('4.6e-7')
assert eps*Q('.562')/2<Q('.000004')
# Use gamma bounds from eighthalt_check.py and F + f = 2 exp(gamma) omega.
assert Q('.5614')+eps/2 < 1/exp_upper('.57722')
assert exp_upper('-.57721')+eps/2 < Q('.5615')
assert Q('.5615')+R[256]/5<Q('.5626')
assert exp_upper('-.5672')<Q('.5672')
levels=[Q(i,64) for i in range(88,513)]
assert exp_upper(2)<Q('7.39')
assert 2*Q(1,3)**41*Q(9,8)/41<Q(1,10**12)
assert Q('.658')**2>Q('6.39')/(2*Q('7.39'))
# Cumulative upper bound on the integral for levels 3 to 4.
integral=Q(0)
A=Q('2.437')
b=Q('1.601')*Q('.5615')
c=Q('.0045')*A/2
for a in levels:
    if a<=2:
        z=max(2/a-Q('.5614'),Q('.5615'))
    elif a<=3:
        z=max(2/a-Q('.5614'), Q('.5615')-2*log_lower(a-1)/a)
    elif a<=4:
        integral+=(log_lower(a-2)+Q(1,10**12))/((a-1)*64-1)
        z=max(2*(1+integral)/a-Q('.5614'),Q('.5615')-2*log_lower(a-1)/a)
    elif a<8:
        z=2*R[int((a-1)*64)]/a+Q('.000004')
    else:
        z=Q(0)
    z=min(b,z)
    assert b>=z>=0
    weight=A*(2*a+Q('1.02'))+Q('1.92')*Q('.658')*exp_upper(Q('.75')*Q('3.685')-(2*a-Q('.98')))
    c+=Q('.5626')*Q('.5672')/Q('.099')*(b-z)*weight/2
    b=z
    if (a*4).denominator==1: print(float(a),float(z),float(c))
d=A/2*Q('.57')*Q('.562')*eps/2+Q('1.1e-9')*exp_upper(4)
print('slope and constant',float(c),float(d))
assert c<Q('20.871') and d<Q('1.5e-7')
