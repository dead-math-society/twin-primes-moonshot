"""Exact rational certificate for sixthsieve.tex. Run with Python 3.9 or later."""
from fractions import Fraction as Q
from math import comb

A=Q(2,3)
data=[-27402,-27020,-26055,-26497,-22687,-20097,-18210,-16757,-15599,-14646,
      -13846,-13158,-12560,-12029,-11554,-11123,-10727,-10360,-10015,-9687,
      -9371,-9063,-8759,-8455,-8145,-7825,-7487,-7124,-6727,-6281,-5768,
      -5163,-4426,-3498,-2277,-586,177,-61,35,-40,0]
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
L=200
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
        first=Q(13,100)
        assert b<=first or a>=first
        target=sc(Q(60,16),mul(x,x)) if b<=first else sc(Q(195,400),x)
        assert min(bern(add(sq,sc(-1,target)),a,b))>=0
        coef=bern(h,a,b)
        upper=sum(max(Q(0),v) for v in coef)/len(coef)
        theta=max(Q(1,2),Q(5,8)-b/4)
        small+=2*(b-a)*upper/(theta*(1-b/4)*(a if i else 1))

base=4*A*energy
# Rational logarithm bounds from the partial fractions in fifthswitch.tex.
def log_upper(v,k):
    t=(v-1)/(v+1)
    return k*sum(2*t**j/j for j in range(1,13,2))+abs(k)*2*abs(t)**13/(13*(1-t*t))
high=(log_upper(Q(25,24),6)+log_upper(Q(16,15),Q(8,3))+
      log_upper(Q(9,8),Q(-10,3))+Q(16,15)+log_upper(Q(3,5),Q(4,3)))
assert high<Q('.409991')
total=base+small+high
for label,v in [('square',base),('small',small),('high',high),('total',total)]:
    print(label,float(v))
assert base<Q("3.010559") and small<Q("0.06035") and total<Q("3.4809")
