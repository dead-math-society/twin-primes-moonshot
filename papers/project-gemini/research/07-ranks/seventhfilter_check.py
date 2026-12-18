"""Integer and rational checks for seventhfilter.tex. Run directly without -O."""
from fractions import Fraction as Q
from math import isqrt, factorial, comb
from seventhwalk import moments, Q as walkscale

data=[2660,2968,2743,2901,2585,2929,2529,2517,1915,1824,1007,
      3052,2985,2826,2855,2798,2386,1772,1079,481,
      2602,2787,2416,2347,1333,768,374,2573,2189,1519,824,297,
      1203,808,259,421]
weights={(i,j):a for (i,j),a in zip(((i,j) for i in range(1,7)
             for j in range(i,13-i)),data)}
assert len(weights)==len(data)==36 and min(data)>0
p=[100000]+[0]*12
for (i,j),a in weights.items():
    p[0]-=a
    p[i]+=a
    p[j]+=a
    p[i+j]-=a
assert p==[30468,29238,23594,17989,12694,7632,3230,-1240,-4962,
           -6071,-5437,-4296,-2839]
assert sum(data)<70000
assert sum((i+j)*a for (i,j),a in weights.items())<8*64100
assert sum(abs(c) for c in p)<200000
assert sum(abs(c)*i for i,c in enumerate(p))<8*100000
assert sum(abs(c)*i*i for i,c in enumerate(p))<96*100000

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
    return tuple(sum((-1)**i*x**(2*i+j)/factorial(2*i+j) for i in range(4))*W//1 for j in (1,0))
assert Q(1,N)**8*W<1
sn,cs=trig(Q(1,2*N))
a,b=trig(Q(1,N))
sh,ch=trig(Q(1,8*N))
d,h=trig(Q(1,4*N))
assert (4+16*64*N)*2*4**12*2*10**8<W
F=H=Y=0
A=[0,0]
B=[0,0]
for i in range(64*N):
    assert max(abs(sn),abs(cs),abs(sh),abs(ch))<=2*W
    t0,t1=W,ch
    pc=p[0]*W+p[1]*ch
    for c in p[2:]:
        t0,t1=t1,2*ch*t1//W-t0
        pc+=c*t1
    ps=pc*S//(W*100000)
    eps=up(S,N)+S//10**8+1
    assert ps-eps>=134*S//1000 and ps+eps<=1196*S//1000
    rcap=up(S*S,ps-eps)-83*S//100
    e=4+16*i
    l=(max(0,abs(sn)-e)*2*N)**2*S//((2*i+1)*W)**2
    u=up(((abs(sn)+e)*2*N)**2*S,((2*i+1)*W)**2)
    err=min(up(S,2*N),up(2*S*N,max(i*i,1)))
    l=max(0,l-err)
    u=min(S,u+err)
    H+=up(4*prod(u,rcap),N)
    if i+1==16*N:
        assert H+up(4*67*S,160)<2*3*S
    x=isqrt((i+1)*S*S//N)+1
    r=up(4*prod(prod(x,u),H),N)
    Y+=prod(r,decay(F,749999,1000000))
    if i<4*N:
        for j,val in enumerate([r,up(r*(i+1),N)]):
            A[j]+=val
            B[j]+=prod(val,decay(F,837,1000))
    F+=2*l*(2*i+1)//(N*N)
    sn,cs=(b*sn+a*cs)//W,(b*cs-a*sn)//W
    sh,ch=(h*sh+d*ch)//W,(h*ch-d*sh)//W
pi=Q('3.14159')
rt=Q('1.41422')
Bd=Q(Y,S)+Q(22,7)*Q(129,128)*Q(decay(F,749999,1000000),S)
print('Fourier quadrature',float(Bd),float(Bd*rt/pi), 'cutoff',F/S)
print('quadrature at four', [i/S for i in A+B])
def low(j,alpha,z,degree):
    r=alpha/2
    denom=exp_bounds(r*z,150)[1]
    return sum(comb(degree,h)*r**h*Q(factorial(j-h-1),factorial(j-1))*
      (1-sum((r*z)**i/factorial(i) for i in range(j-h))/denom) for h in range(degree+1))
assert exp_bounds(Q('6'))[0]>401
assert exp_bounds(Q('0.4'))[1]*Q('.837')<Q(5,4)
assert exp_bounds(Q('.70'))[0]>2
assert exp_bounds(Q('.70'))[1]<Q('2.015')
assert Q('.745')*(Q('2.015')-1)/Q('.28')<Q('2.71')
lowB=64*rt/pi*low(100,Q(3,2),Q(39),2)
ub=lowB+Q('1.0000001')*rt/pi*Bd
print('B100',float(lowB),float(ub))
for alpha,j in [(Q(5,2),1),(Q(7,2),0)]:
    l=low(16,alpha,Q(6),3)
    t=2**(int(alpha)-1)*rt/pi*(Q(A[j],S)*l+Q(B[j],S)*Q(401,400)**3)
    t+=Q(8,(int(alpha)+1-j)*4**(int(alpha)+1-j))*(exp_bounds(alpha*Q('.18'))[1]/2+
          Q('3.33')*Q(5,2)**15*(alpha/2)**16/factorial(15))
    print('weighted',float(t))
    assert t<[Q('1.163'),Q('.502')][j]
assert ub<Q('.216455') and Bd<Q('.48084')
assert Q(1,1)/Q('.134')-Q('.83')<Q('6.7')
assert Q(1,1)/Q('1.196')-Q('.83')>Q('.006')
assert Q('.18')>Q('.5')-Q('.57721')+Q('.25')
assert 4*(Q('.5')-Q('.57721')+Q('.70'))<Q('2.5')
assert Q(15,8)**2*Q(22,7)<Q('3.33')**2
assert exp_bounds(Q('39'))[0]>1+4*(10**8)**2
assert Q(3,4)*(1-Q(64,10**8))>Q('.749999')
assert (1+Q(1,4*10**16))**2<Q('1.0000001')
assert Q('2')/Q('.134')**2<112 and Q(6)/Q('.134')**2+8/Q('.134')**3<3700
assert Q('112')/Q('.14')<1000
assert Q('3700')/Q('.14')+Q('112')**2/(4*Q('.07')**3)<10**7

m=10
r=Q('0.6')
v=Q(3,7)
A10=Q(2,3)*(Q(5,2)**m/factorial(m-1)/Q('9.5')+
          (1+Q('2.71')*Q(5,7)**m)/2/exp_bounds(Q('2.5')*Q('.57721'))[0])
assert A10<Q('.088')
assert Q(moments(True)[90],walkscale)<Q('.386')
aerr=Q('.641')*Q('.386')*Q('.088')*r**10+3*Q('.088')*r**99
assert aerr<Q('.000132')
e1=4*10**8*Q('6.53')*r**100
e2=Q('6.7')*(Q(4,3)*Q('6.53')*r**65/(1-r)+65*Q('.655')**64/Q('.345')+40*r**36)
e3=2*r**36*(2600*Q(2,3)*Q('6.53')*r**64)
assert e1+e2+e3<Q('.000003') and Q('.655')**2>v
e4=Q(4,3)*Q('.502')*(Q('.00134')*r**17/(1-r)**2+r**25/(1-r))
e4+=Q('.4')*Q('.502')*r**16/(1-r)
e4+=Q('1.163')*(Q('.07')*v**16+Q('.08')*v**24)/(1-v)
assert e4<Q('.000148')
print('A error, early, late', float(aerr),float(e1+e2+e3),float(e4))
G=Q('.83')*(Q('1.80843')*Q('.18369827')+Q('.000741'))+Q('.216455')*Q('.18640206')+Q('.000151')
print('B bound',float(G))
assert G<Q('.316845')

