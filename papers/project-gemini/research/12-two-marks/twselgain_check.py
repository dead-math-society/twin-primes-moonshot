"""Exact Selberg certificate in twsel.tex, adapted from sixthsieve_check.py."""
from fractions import Fraction as Q
from math import comb

A=Q(79,100)
data=[-110000, -43067, -28678, -22393, -18691, -16189, -14359, -12947, -11816, -10884, -10099, -9424, -8832, -8303, -7825, -7384, -6973, -6584, -6211, -5848, -5490, -5132, -4768, -4392, -3999, -3580, -3127, -2627, -2066, -1423, -670, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
N=len(data)-1
assert N==40
def add(*pp):
    return [sum((p[i] for p in pp if i<len(p)),Q(0)) for i in range(max(map(len,pp)))]
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r
def sc(a,p):return [a*b for b in p]
def integ(p):return [Q(0)]+[a/(i+1) for i,a in enumerate(p)]
def val(p,t):
    v=Q(0)
    for a in reversed(p):v=v*t+a
    return v
def integral(p,a,b):
    w=integ(p)
    return val(w,b)-val(w,a)
def subst(p,a,b):
    # p(a+b*t)
    return [b**i*sum(p[j]*comb(j,i)*a**(j-i) for j in range(i,len(p))) for i in range(len(p))]
def bern(p,a,b):
    f=subst(p,a,b-a)
    d=len(f)-1
    return [sum(f[j]*Q(comb(i,j),comb(d,j)) for j in range(i+1)) for i in range(d+1)]

one=[Q(1)]
x=[Q(0),Q(1)]
y=[Q(1),Q(-1)]
phi=[]
m0=m1=Q(0)
primitive=[]
for i in range(N):
    a=Q(i,N)
    slope=Q((data[i+1]-data[i])*N,10000)
    p=[Q(data[i],10000)-slope*a,slope]
    phi.append(p)
    f0=integ(p)
    f1=integ(mul(x,p))
    f0[0]+=m0-val(f0,a)
    f1[0]+=m1-val(f1,a)
    primitive.append((f0,f1))
    m0=val(f0,Q(i+1,N))
    m1=val(f1,Q(i+1,N))
c=1-m0+m1
energy=Q(1)
small=Q(0)
L=32
for i in range(N):
    p=phi[i]
    f0,f1=primitive[N-i-1]
    d=add(one,sc(-1,mul(y,add([c],mul(x,p),subst(f0,Q(1),Q(-1))))),
          subst(f1,Q(1),Q(-1)))
    energy+=integral(mul(p,add(x,sc(-1,d))),Q(i,N),Q(i+1,N))
    sq=sc(A,mul(d,d))
    h=add(sc(Q(1,2),x),sc(-1,sq))
    if i==0:
        assert h[0]==0
        h=h[1:]
    for j in range(L):
        a=Q(i*L+j,N*L);b=a+Q(1,N*L)

        if a>=Q(4,5):
            assert min(bern(add([1-A],sc(-1,h)),a,b))>=0
            if a<Q(5,6):assert max(bern(h,a,b))<=0
            continue
        coef=bern(h,a,b)
        upper=sum(max(Q(0),v) for v in coef)/len(coef)
        theta=Q(1,2)-b/4
        small+=2*(b-a)*upper/(theta*(a if i else 1))
total=4*A*energy+small+(1-A)*Q(10,3)
print('Selberg energy, small residual, full multiplier', float(4*A*energy), float(small), float(total))
assert 4*A*energy<Q('3.45958')
assert small<Q('.00765') and total<Q('4.168')
