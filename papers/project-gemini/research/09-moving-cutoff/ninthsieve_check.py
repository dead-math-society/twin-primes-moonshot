"""Rational verification for ninthsieve.tex. Run with assertions enabled."""
from fractions import Fraction as Q
from math import factorial

# Table columns Y,A,B,U have common denominator 10000.
V=[(2000,830,1850,2430,4799),(3000,885,1760,2455,4866),(4000,915,1710,2465,4899),(6000,940,1680,2475,4933),(8000,955,1665,2480,4949),(12000,970,1650,2485,4966),(24000,985,1640,2490,4983),(100000,996,1630,2498,4995)]
def shape(row,M=10):
 d,Y,A,B,U=row
 q=Q('.5')+Q('24.002')/d
 assert q < Q(29,56)
 assert q+Q(2*B,10000)<1
 assert 4*q-Q(3*A,10000)<Q(403,266)
 assert 7*q/4-Q(3*A,40000)<Q(403,532),(row,float(7*q/4-Q(3*A,40000)))
 assert Q(Y,10000) < min(Q('.1')-Q('33.604')/d,Q('.5')-Q('456.04')/d)
 assert Q(U,10000)<Q('.5')-Q('40.01')/d
 Cost=[0]*7
 scale=10**14
 def rec(L,sumlo,sub,prod,rep):
    k=len(L)
    hi=5000-sumlo
    prev=L[-1] if k else Y
    lo=max(prev,U-sumlo-k*M)
    if hi>=lo and not any(A<lo+s and hi+s+n*M<B for n,s in sub):
       Cost[k+1]+=(scale*10000*M**k+prod*lo-1)//(prod*lo)
    for x in range(prev,hi//2+1,M):
       if any(A<s+x and s+x+(n+1)*M<B for n,s in sub):continue
       nr=rep+1 if x==prev else 1
       rec(L+[x],sumlo+x,sub+[(n+1,s+x) for n,s in sub],prod*x*nr,nr)
 rec([],0,[(0,0)],1,0)
 print(d,[v/scale for v in Cost],sum(Cost)/scale,flush=True)
 return Q(sum(Cost),scale)

def expbounds(x):
    x=Q(x)
    assert 0<=x<100
    p=sum(x**i/factorial(i) for i in range(101))
    return p,p+x**101/factorial(101)/(1-x/102)

def einbound(x):
    return sum(x**i/(i*factorial(i)) for i in range(1,60))+x**60/(60*factorial(60))/(1-x/61)

assert Q(2)/(Q(5,8)-Q(1,2000)) < Q("3.203")
assert Q(".5672")*expbounds(".5672")[0]>1
assert Q(".5615")*expbounds(".57721")[0]>1+Q("1e-6") # Euler lower bound in eighthalt
scale=10**14
def up(n,d):return (n+d-1)//d
R=[scale]*65
for i in range(65,449):R.append(up(sum(R[-64:]),i))
assert R[448]<8*scale*Q("1.27e-7")
Z=[int(scale*Q("1.603")*Q(".5615"))]+[up(64*R[i-64],i) for i in range(72,512)]+[0]
assert all(x>=y for x,y in zip(Z,Z[1:]))
# grid t=n/128. The integer argument to qbar is 3200 times B_a.
def qbar(x):
    if x<0:return 0
    if x<3200:return 3200*10000
    return 5672*(x+3200)
mx=0
for n in range(1,398):
    val=sum((Z[i-72]-Z[i-71])*(qbar(i*50+32+n*25)+qbar(i*50+32-(n-1)*25))
            for i in range(72,513))
    mx=max(mx,Q(val,scale*2*3200*10000))
print("averaged density factor",float(mx))
assert mx<Q("1.645") and Q(397,128)>Q("3.1")
assert Q(Z[0],scale)*Q(".5672")/2<Q(".256")

# Angular bounds.
K=Q("4.31")*Q(9,4)*Q(9,8)
l=Q("1.75")
assert einbound(l)<Q("2.947")
assert K*Q(2,3)*(3/l)**3 < 4*expbounds(3+Q("2.1")*l-Q("1.5")*Q("2.947"))[0]
l=Q("3.6")
assert einbound(l)<Q("13.049")
assert K*32 < Q("6.3e-7")**2*expbounds(15*l-Q("1.5")*Q("13.049"))[0]
pi=Q("3.14159")
assert Q(".9428")**2<Q(8,9)
assert (Q(2**76,74*factorial(76))/pi+expbounds(3*Q(22,7))[1]*(2/pi)**76/(2*pi))<Q("3e-10")*Q(".9428")**76
assert 33*13*(3*5+1)*13*25<4000000
assert (Q("4.874")*Q("1.645")+Q(".256")*2+4000000*Q("6e-10")+Q("1e-12"))/2 < Q("4.27")
base=(Q("4.874")*Q(".562")*Q("1.27e-7")+Q("1.61")*Q(".57")**2*Q("6.3e-7"))/2
assert expbounds("6.91")[0]>1000
assert base*(Q(".5")+Q("6.91")*Q(".0572")) < Q("3.1e-7")

D=[Q(x,100) for x in (506,429,399,378,368,358,348,339)]
C=[Q(x,1000) for x in (1052,956,923,893,880,867,852,836)]
for row,r in zip(V,D):
    d,Y,A,B,U=row
    th=Q('24.002')/d
    assert th<Q(1,42) and Q('.0004')/d<(1-42*th)/4
    assert 2*(2*th+Q('.0004')/d)<Q(Y,10000)
    assert shape(row)<r
for i,(d,*_) in enumerate(V):
    avg=sum(r*(Q(d,V[k][0])-(Q(d,V[k+1][0]) if k+1<len(V) else 0))
            for k,r in enumerate(D) if k>=i)
    c=(Q(".0572")*avg+Q(".0005")*D[-1])*Q("4.27")
    print("d, average density, slope",d,float(avg),float(c))
    assert c<C[i]

# Alternative with Maynard alone, Y=.1-33.604 alpha.
assert Q(".5615")+Q(R[256],scale*5)<Q(".5626")
assert Q("33.604")>Q("24.002")*Q("1.4")+Q(".0004")
assert Q(".1")-Q("33.604")/2000<Q(".5")-Q("456.04")/2000
assert Q(".1")-Q("33.604")/2000>Q(".083")
assert Q("5.626")/(1-Q("336.04")/2000000)<Q("5.627")
for d,c in [(2000,1517),(2500,1488),(3000,1470)]:
    z=Q("336.04")/d
    ratio=sum(z**i/(i+1) for i in range(20))+z**20/(21*(1-z))
    slope=Q("4.27")*(Q(".0572")*Q("5.626")*ratio+Q(".0005")*Q("5.627"))
    print("Maynard only",d,float(slope))
    assert slope<Q(c,1000)
