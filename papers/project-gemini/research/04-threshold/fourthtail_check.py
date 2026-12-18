"""Outward rational checks for fourthtail.tex, using only the standard library."""
from fractions import Fraction as Q
from math import factorial
lo, hi = Q(314159,100000), Q(314160,100000)
def atan_inv(d,terms):
    return sum(Q((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(terms))
assert lo<16*atan_inv(5,8)-4*atan_inv(239,5)
assert 16*atan_inv(5,9)-4*atan_inv(239,4)<hi
def log_upper(x):
    y = (x-1)/(x+1)
    assert 0 <= y < 1
    return 2*(sum(y**i/i for i in range(1,61,2))+y**61/(61*(1-y*y)))
Cinf=log_upper(Q(2))+sum(2*log_upper(Q(k,k-1))/(4*k-2) for k in range(2,129))+Q(1,254)
print('Cinf',float(Cinf))
assert Cinf<Q(1171,1000)
assert Q(1,2)-lo**2/24<Q('.089')
e=Q(126,100)
E=sum(e**k/factorial(k) for k in range(30))+e**30/factorial(30)/(1-e/31)
assert E<Q(35255,10000)
e=Q('1.171')
E=sum(e**k/factorial(k) for k in range(30))+e**30/factorial(30)/(1-e/31)
print('Einfinity',float(E))
assert E<Q('3.22522')
def tail(q,r):
    assert r>q and (r-q)%2
    A=4*q/lo*2**r/factorial(r)/(r-q)/(1-Q(4,(r+1)*(r+2)))
    B=4/lo*Q('3.22522')**q*(4/(lo*q))**r/(1-(4/(lo*q))**2)
    B+=4*q*Q('.089')/lo*Q('3.5255')**(q+2)*(4/(lo*(q+2)))**r/(1-(4/(lo*(q+2)))**2)
    return A+min(B,4/lo*Q('3.5255')**q*(4/(lo*q))**r/(1-(4/(lo*q))**2))
def mixed(k):
    return ((k-2)*tail(k-3,k+2)+(k-4)*tail(k-1,k+2))/2
for k, bound in [(6,'.155'),(7,'.0276'),(8,'.00566'),(9,'.00117'),(10,'.000227'),
                 (12,'.00000689'),(16,'2.69e-9'),(20,'4e-13'),(40,'1.51e-36'),(100,'1.72e-128')]:
    b=mixed(k)
    print('K',k,float(b))
    assert b<Q(bound)
for q,bound in [(3,'.077'),(4,'.00884'),(5,'.00123'),(6,'.000182')]:
    print('q',q,float(tail(q,q+5)))
    assert tail(q,q+5)<Q(bound)
assert 2+4*log_upper(Q(2))-lo**2/6<Q('3.128')
# Sharper upper bound for J_{q+3,q} from cotangent truncated at x^7.
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j]+=u*v
    return c
def cot_bound(q,r):
    t=[Q(1),-Q(1,12),-Q(1,720),-Q(1,30240),-Q(1,1209600)]
    assert sum(c*hi**(2*j) for j,c in enumerate(t))>0
    v=[Q(1)]
    for _ in range(q):
        v=mul(t,v)
    return 2**q/(lo*factorial(r-1))*sum(w*hi**(2*i+r-q)/(2*i+r-q) for i,w in enumerate(v))
for q in range(2,7):
    print('J',q+3,q,float(cot_bound(q,q+3)))
    print('one-sided',q,float(tail(q,q+5)/2+2*cot_bound(q,q+5)))
for q,model,loss,ratio in [(2,'3.128','.519','1.112'),(3,'5.040','.0371','1.182'),(4,'7.010','.00458','1.140'),(5,'9.0022','.000667','1.11')]:
    if q>=3: assert 2*q-1+cot_bound(q,q+3)<Q(model)
    assert tail(q,q+5)/2+2*cot_bound(q,q+5)<Q(loss)
    assert Q(model)*Q(ratio)+Q(loss)<2*q
assert cot_bound(2,3)<Q('1.128')
assert cot_bound(3,4)<Q('.651')
assert cot_bound(4,5)<Q('.291')
assert 4-Q('.519')-Q('3.128')-Q('.31')*Q('1.128')>0
assert 6-Q('.0371')-Q('5.040')-Q('1.4')*Q('.651')>0
assert 8-Q('.00458')-Q('7.010')-3*Q('.291')==Q('.11242')
