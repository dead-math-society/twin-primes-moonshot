"""Poisson uniformization certificate for eighthcube.tex. Run Python 3 without -O."""
from fractions import Fraction as Q
from math import isqrt
S=10**20
N=74
K=26
def up(a,b):return (a+b-1)//b
def upper_log2():
    return 2*sum(Q(1,n*3**n) for n in range(1,51,2))+Q(9,4*51*3**51)
z=Q(5,2)*upper_log2()
pois=[isqrt(S*S//32)+1]
for i in range(1,K+1):
    pois.append(up(pois[-1]*z.numerator,i*z.denominator))
assert z<2
tail=up(pois[-1]*2*(K+2),(K+1)*K)
def advance(v,r):
    # Law of the accepted count, capped at N, in units of 1/S.
    vector=v[:]
    result=[p*pois[0] for p in vector]
    for a in pois[1:]:
        send=[p if i<r else up(3*p,5) for i,p in enumerate(vector)]
        nxt=[0 if i<r else up(2*p,5) for i,p in enumerate(vector)]
        nxt[-1]=vector[-1]
        for i in range(N):nxt[i+1]+=send[i]
        vector=nxt
        for i in range(N+1): result[i]+=a*vector[i]
    return [up(x,S)+tail for x in result]
def survival(r,pos):
    v=[S]+[0]*N
    ans=[Q(1)]
    for k in range(1,N+1):
        v=advance(v,r)
        if pos: v[:k]=[0]*k
        else: v[k:]=[0]*(N+1-k)
        ans.append(Q(sum(v),S))
    return ans
down=survival(N,False)
J=30
T=[Q(5,2)*Q(3,5)**J]*(N+1)
for r in range(J):
    for i,x in enumerate(survival(r,True)):
        T[i]+=Q(3,5)**r*x
cost=sum(Q(6,5)**i*down[i]*T[N-i] for i in range(N+1))
coeff2=Q(3)*Q('4.31')*Q(9,8)*Q(2,5)*cost
print('sorted cost',float(cost),'coefficient',float(coeff2)**.5)
assert cost<Q('1.0202') and coeff2<Q('2.437')**2
