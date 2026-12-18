"""Exact checks for seventhsieve.tex. Run with Python 3.9 or newer."""
from fractions import Fraction as Q
from math import comb

A=Q(2,3)
data=[-26509,-25974,-25484,-24999,-25060,-23164,-23071,-20550,-20629,-18757,
      -17319,-17445,-16304,-16394,-15465,-14687,-14591,-13924,-13783,-13200,
      -13071,-12554,-12433,-11966,-11849,-11422,-11032,-10670,-10331,-10010,
      -9701,-9402,-9108,-8814,-8516,-8208,-7886,-7535,-7145,-6700,-6180,-5557,
      -4788,-3810,-2533,-790,236,-72,24,-10,10]
N=40
layers=[(2,14,0,10,7663),(4,13,10,20,8239),(5,12,20,30,9053),
        (7,11,30,40,10321),(8,10,40,46,11976)]
assert len(data)==N+1+2*len(layers)
jumps={k for a,b,*_ in layers for k in (a,b)}
bands=[(Q(a,N),Q(b,N),Q(c,1000),Q(d,1000),Q(l,10000)) for a,b,c,d,l in layers]
L=200
for a,b,c,d,l in bands:
    assert 4*d<a<b<min(Q(2,5)-Q(14,5)*d,2-38*d)
    assert all(x*N*L%1==0 for x in (a,b,c,d))
extra=sum((d-c)*(b-a)*l for a,b,c,d,l in bands)
extracost=sum((d-c)*((b-a)**2+(b*b-a*a)/2)*l*l for a,b,c,d,l in bands)
M=1-extra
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
    j=i+sum(1 for k in jumps if k<=i)
    a=Q(i,N)
    slope=Q((data[j+1]-data[j])*N,10000)
    p=[Q(data[j],10000)-slope*a,slope]
    phi.append(p)
    f0=integ(p)
    f1=integ(mul(x,p))
    f0[0]+=m0-val(f0,a)
    f1[0]+=m1-val(f1,a)
    primitive.append((f0,f1))
    m0=val(f0,Q(i+1,N))
    m1=val(f1,Q(i+1,N))
c=M-m0+m1
energy=M*M+extracost
small=Q(0)
for i in range(N):
    p=phi[i]
    f0,f1=primitive[N-i-1]
    d=add([M],sc(-1,mul(y,add([c],mul(x,p),subst(f0,Q(1),Q(-1))))),
          subst(f1,Q(1),Q(-1)))
    energy+=integral(mul(p,add([Q(0), M],sc(-1,d))),Q(i,N),Q(i+1,N))
    state=None
    for j in range(L):
        a=Q(i*L+j,N*L);b=a+Q(1,N*L)
        sig=tuple(a<1+u-v for e,f,c0,d0,l in bands for u in (c0,d0) for v in (e,f))
        if state!=sig:
            state=sig
            D=add(d,[extra])
            for e,f,c0,d0,l in bands:
                if e<=a<f: D=add(D,[Q(0),-l*(d0-c0)])
                for u,sign in [(c0,1),(d0,-1)]:
                    for v,side in [(e,1),(f,-1)]:
                        w=1+u-v
                        if a<w:
                            assert b<=w
                            D=add(D,sc(sign*side*l/2,[w*w,-2*w,Q(1)]))
            sq=sc(A,mul(D,D))
            h=add(sc(Q(1,2),x),sc(-1,sq))
            if i==0:
                assert h[0]==0
                h=h[1:]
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

assert base<Q('2.996104') and small<Q('.067290') and total<Q('3.47339')
