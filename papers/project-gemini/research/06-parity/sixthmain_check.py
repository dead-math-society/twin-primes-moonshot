"""Rational and integer bounds for the positional Fourier transfer.
Run from the source directory in Python 3, without -O.
"""
from fractions import Fraction as Q
from math import isqrt, factorial, comb
S=10**15
N=2**14
def up(a,b): return -(-a//b)
def sq(x): return up(x*x,S)
def prod(x,y): return up(x*y,S)
def decay(f,p,q):
    m=1<<20
    x=up(S*S*m*q, S*m*q+f*p)
    for i in range(20):
        x=sq(x)
    return x
def exp_bounds(x,n=60):
    p=sum(x**i/factorial(i) for i in range(n+1))
    return p,p+x**(n+1)/factorial(n+1)/(1-x/(n+2))
W=10**24
def trig(x):
    def floor(y):return (y*W)//1
    return tuple(floor(sum((-1)**i*x**(2*i+j)/factorial(2*i+j) for i in range(4))) for j in (1,0))
assert Q(1,N)**8*W<1
sn,cs=trig(Q(1,2*N))
a,b=trig(Q(1,N))
F=H=0
Y=0
M=[0,0]
D=[0,0]
for i in range(64*N):
    assert abs(sn)<=2*W and abs(cs)<=2*W
    e=4+16*i
    l=(max(0,abs(sn)-e)*2*N)**2*S//((2*i+1)*W)**2
    u=up(((abs(sn)+e)*2*N)**2*S,((2*i+1)*W)**2)
    err=min(up(S,2*N),up(2*S*N,max(i*i,1)))
    l=max(0,l-err)
    u=min(S,u+err)
    H+=up(4*u,N)
    x=isqrt((i+1)*S*S//N)+1
    r=up(4*prod(prod(x,u),H),N)
    Y+=prod(r,decay(F,749999,1000000))
    if i<2*N:
        for d,v in enumerate([r,up(r*(i+1),N)]):
            M[d]+=v
            D[d]+=prod(v,decay(F,640,1000))
    F+=2*l*(2*i+1)//(N*N)
    sn,cs=(b*sn+a*cs)//W,(b*cs-a*sn)//W
pi=Q('3.14159')
rt=Q('1.41422')
Bd=Q(Y,S)+8*Q(22,7)*Q(129,128)/8*Q(decay(F,749999,1000000),S)
print('Fourier quadrature',float(Bd),float(Bd*rt/pi), 'cutoff',F/S)
print('quadrature at two', [i/S for i in M+D])
def low(j,alpha,z,degree):
    r=alpha/2
    denom=exp_bounds(r*z,150)[1]
    return sum(comb(degree,h)*r**h*Q(factorial(j-h-1),factorial(j-1))*
      (1-sum((r*z)**i/factorial(i) for i in range(j-h))/denom) for h in range(degree+1))
assert exp_bounds(Q('6'))[0]>401
assert exp_bounds(Q('39'))[0]>1+4*(10**8)**2
assert exp_bounds(Q('0.3'))[1]*Q('.925')<Q(5,4)
assert Q(3,4)*(1-Q(64,10**8))>Q('.749999')
assert (1+Q(1,4*10**16))**2<Q('1.0000001')
lowB=60*rt/pi*low(100,Q(3,2),Q(39),2)
ub=lowB+Q('1.0000001')*rt/pi*Bd
print('B100',float(lowB),float(ub))
assert ub<Q('1.809')
assert ub < Q('1.80843') and Bd < Q('4.01729')
assert Q(15,8)**2*Q(22,7)<Q('3.33')**2
assert exp_bounds(Q('3.62'))[0]>37
assert exp_bounds(Q(2,3))[1]*Q('.64')<Q(5,4)
assert exp_bounds(Q(1))[0]>Q(8,3)
for j in (10,):
    for alpha,d,bound in [(Q(5,2),1,Q('6.53')),(Q(7,2),0,Q('16.14'))]:
        l=low(j,alpha,Q('3.62'),3)
        t=2**(int(alpha)-1)*rt/pi*(Q(M[d],S)*l+Q(D[d],S)*Q(37,36)**3)
        t+=Q(8,(int(alpha)+1-d)*2**(int(alpha)+1-d))*(exp_bounds(alpha*Q('.56'))[1]/2+
              Q('3.33')*Q(3,2)**(j-1)*(alpha/2)**j/factorial(j-1))
        print(j,d,'integrals',M[d]/S,D[d]/S,float(t))
        assert t<bound
for alpha,target in [(Q(3,2),10),(Q(7,2),40)]:
    power=2 if alpha==Q(3,2) else 3
    l=Q('6.4')*(rt if power==2 else 4*rt)/pi*(1+alpha/(2*(64-power)))**power
    b=8/(alpha+Q(1,2))*(exp_bounds(alpha*Q('.8'))[1]/2+4*4**63*(alpha/2)**64/factorial(63))
    assert l+b<target
    print('Crude integral',float(l+b))
rho=Q('.6')
v=Q(3,7)
A=Q(3,2)**10/factorial(9)/Q('8.5')+(1+Q('.562')*rho**10+v**10)/exp_bounds(Q('1.5')*Q('.57721'))[0]
assert A<Q('.42225')
assert exp_bounds(Q('.57721'))[0]*Q('.562')>1
assert exp_bounds(Q('1.277'))[0]*Q('.28')>1
assert exp_bounds(Q('.29721'))[0]*Q('.745')>1
assert exp_bounds(Q('.28'))[1]<=1+Q('1.16')*Q('.28')
assert exp_bounds(Q('.42'))[1]*Q(13,24)<=Q('.83')
assert Q('.562')*Q('1.16')*Q('.745')+Q('.83')*Q('.745')**2<1
assert Q(218576677269,2**40)+2*rho**36<Q('.2')
err=Q(4,3)*Q('6.53')*(Q('.00134')*rho**11/(1-rho)**2+rho**25/(1-rho))
err+=Q('16.14')*(Q('.07')*v**10+Q('.08')*v**24)/(1-v)
u=Q('.655')
assert u*u>v
rest=Q(4,3)*Q('6.53')*rho**65/(1-rho)+65*u**64/(1-u)+40*rho**36
print('Errors',float(err),float(rest))
assert err+rest<Q('.000741')

assert err<Q('.000740') and rest<Q('.000001')
for d in [0,1]:
    assert M[d]<S*Q(['14.598','17.458'][d])
    assert D[d]<S*Q(['4.489','3.936'][d])
coef=Q('.222705')
assert 8/pi*Q('.42225')*Q('.13853961')*(Q('1.80843')*Q('.18369827')+Q('.000741'))<coef**2
assert 9*Q(8,5)*coef==Q('3.206952')
bd=9*Q(8,5)*coef*Q(8,9)**50+Q(252,13)*Q(8,21)**50+Q(1,10**20)
assert bd<Q('.008881092')
assert 18*coef*Q(8,9)**50+Q(1,10**20)<Q('.011102')
print('Upper bound at K=100',float(bd))
assert (Q('.293267')+Q('.0995')-Q('.36644'))/Q('1.324')>Q('.019884')
assert 2+bd-Q('.019884')<Q('1.989')
assert 2-Q('1.9911')-bd>Q('.0000189')
