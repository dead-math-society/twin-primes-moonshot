"""Outward rational checks for fourthsieve.tex, Python 3."""
from functools import lru_cache
D,T=63000,10**12
def up(a,b):
    return -(-a//b)

@lru_cache(None)
def lo(m,n):
    assert n <= m <= 5*n
    p,q=m-n,m+n
    return sum((2*T*p**j)//(j*q**j) for j in range(1,81,2))

def hi(m,n):
    assert 2*T*2**81*9 <= 81*3**81*5
    if m>5*n:
        return lo(m,2*n)+lo(2,1)+82
    return lo(m,n)+41

# Bound J(s) using interval sums, s on the 1/D grid.
theta=4*D//7
top=5*D
Jl=[0]*(top+1)
Ju=[0]*(top+1)
for i in range(3*D+1,top+1):
    Jl[i]=Jl[i-1]+lo(i-2*D-1,D)//(i-D)
    Ju[i]=Ju[i-1]+up(hi(i-2*D,D),i-D-1)

def check(a,b,split,level1,level2):
    s=theta*D//a
    assert s*a==theta*D and 4*D<=s<=6*D
    lower=7*(lo(s-D,D)+sum(Jl[i-1]//i for i in range(3*D+1,s-D+1)))//2
    loss=0
    for i in range(a,b):
        t=level1 if i<split else level2
        j=up((t-i)*D,a)
        assert j<=top and (t-i-1)>=a
        den=min(i*(t-i),(i+1)*(t-i-1))
        loss+=up(D*(T+Ju[j]),den)
    A=lower-loss
    M=up(hi(D-a,a)+hi(D-b,b),2)
    def V(l,h):
        return sum(up(D*hi(D-i-b,b),2*i*(D-i)) for i in range(l,h))
    whole=V(a,D-2*b)
    other=V(2*D//7,D-2*b)
    print('scale, lower S1, upper penalty, A lower, M upper, V upper, tail upper')
    print(T,lower,loss,A,M,whole,other)
    print('A-4V, A-4tail, A-4V-M',A-4*whole,A-4*other,A-4*whole-M)
    return A,M,whole,other
first=check(D//10,D//3,2*D//7,theta,D//2)
second=check(3*D//25,3*D//8,D//8,theta,5*D//8)
A,M,V,H=first
assert A*10000 >= 17163*T and (A-4*H)*10000 >= 16854*T
assert M*100000 <= 144519*T and V*100000 <= 24553*T
assert 100*(A-M)>110*V
assert 1000*(A-M-4*H)>1009*(V-H)
A,M,V,H=second
assert A*10000 >= 15619*T and (A-4*V)*10000 >= 12577*T
assert M*100000 <= 125163*T and V*100000 <=7606*T
assert 1000*(A-4*V-M)>6*T
assert (first[2]-first[3])*100000 < 23780*T
assert first[0]*10**6>=1716310*T and first[1]*10**6<=1445186*T and first[2]*10**6<=245522*T
assert first[3]*10**6<=7724*T
assert second[0]*10**6>=1561929*T and second[1]*10**6<=1251628*T and second[2]*10**6<=76052*T
