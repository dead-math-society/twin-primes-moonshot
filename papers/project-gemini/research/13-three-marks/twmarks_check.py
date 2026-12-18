"""Two marks with a mixture of five sifting limits. All assertions use integers or fractions."""
from array import array
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod

Z=11
BASE=304
bands=range(Z,28)
weights=dict(enumerate([87,33,36,68,80],Z))
single=dict(enumerate([58,80,104,160,228,216,200,176,152,152,152,152,128,128,104,68,36],Z))
def acc(i): return sum(w for b,w in weights.items() if b<=i)
def pair(i,j): return max(0,single[i]+single[j]-acc(i))

def ceil(x,y): return -(-x//y)

Q=200000 # sieve function grid
W=10**15
@lru_cache(None)
def tables():
    # Upper bounds on s*F(s)*exp(-gamma) and lower on s*f(s)*exp(-gamma)
    top=array('q',[2*W])*(2*Q+1)
    bot=array('q',[0])*(2*Q+1)
    TOP, BOT=top[:],bot[:]
    for i in range(2*Q+1,6*Q+1):
        j=i-Q
        top.append(top[-1]+ceil(BOT[j],j-1))
        bot.append(bot[-1]+TOP[j-1]//j)
        TOP.append(TOP[-1]+bot[j-1]//j)
        BOT.append(BOT[-1]+ceil(top[j],j-1))
    return top,bot
@lru_cache(None)
def initial(b,d=600):
    """Upper cost of the unmarked term at sifting limit b/100, level d/1000."""
    top,_=tables()
    return F(1000*top[ceil(Q*d,10*b)],d*W)

def twice_rho(x,M):
    return 6*M//5 if x<=M//5 else min(M+x,2*M-3*x)

@lru_cache(None)
def marked(j,d=0,M=3000):
    """Cost for all terms with largest mark in j. Level max(rho(t),d/1000)."""
    assert M%3000==0 and 0<=d<=625
    top,bot=tables()
    pos=neg=0
    def v(t):return max(twice_rho(t,M),d*M//500)-2*t
    for t in range(j*M//100,(j+1)*M//100):
        # v=level-t affine and decreasing, units of 1/(2M)
        hi,lo=v(t),v(t+1)
        assert 2*Z*M<=lo*50<=hi*50<=5*Z*M
        left,right=bot[lo*50*Q//(Z*M)],bot[hi*50*Q//(Z*M)]
        # Multiply chord of lower sieve function and tangent of reciprocal at midpoint.
        a,b=2*t+1,hi+lo
        D=a*b
        E=a*(hi-lo)-b
        # At the midpoint integral of linear terms vanishes. Mean of u^2 = 1/3 for [-1,1].
        neg+=4*M*(3*(left+right)*D-(right-left)*E)//(3*D*D)
    for i in range(Z,j+1):
        w=pair(i,j)
        if w==0:continue
        # Diagonal has j<20 so level is independent of both variables.
        subtotal=0
        l,r=j*M//100,(j+1)*M//100
        a,b=i*M//100,(i+1)*M//100
        for t in range(l,r+1):
            x=v(t)
            for s in range(a,b+1):
                H=x-2*s
                assert Z*M<=H*50<=4*Z*M
                y=(1+(t>l and t<r))*(1+(s>a and s<b))
                subtotal+=y*ceil(2*M*top[ceil(H*50*Q,M*Z)],t*s*H)
        pos+=w*F(subtotal,4*(1+(i==j)))
    return (pos-neg*single[j])/(BASE*W)

def multiplier():
    a=sum(w*initial(b) for b,w in weights.items())/BASE
    b=sum(marked(j) for j in bands)
    print("Unmarked, signed marks, multiplier",float(a),float(b),float(a+b))
    return a+b

def delta(seq):
    vis=[q for q in seq if q in bands]
    cost=acc(min(seq))-sum(single[q] for q in vis)+sum(pair(i,j) for i,j in combinations(vis,2))
    return max(-cost,0)

def lists(r,k,a=Z):
    if r==1:
        if k>=a: yield [k]
        return
    for i in range(a,k//r+1):
        for p in lists(r-1,k-i,i):
            yield [i]+p

@lru_cache(None)
def volume(r,k):
    return F(sum((-1)**i*comb(r,i)*(k-i)**(r-1) for i in range(k)),factorial(r-1))

def correction():
    Y=10**18
    total=0
    for r in range(2,10):
        e=count=0
        for k in range(1,r):
            V=volume(r,k)
            for seq in lists(r,100-k):
                g=delta(seq)
                if not g: continue
                count+=1
                N=prod((i+1)*r-k for i in seq)
                D=prod(i*(i+1)*r for i in seq)
                E=prod(factorial(j) for j in Counter(seq).values())
                e+=ceil(Y*100*V.numerator*g*N,BASE*V.denominator*D*E)
        print("Factors, cells, mass",r,count,float(F(e,Y)))
        if r==4: assert count==2060 and F(e,Y)<F(".037400966627")
        elif r==5: assert count==2002 and F(e,Y)<F(".003078213369")
        else: assert e==count==0
        total+=e
    return F(10*total,3*Y)

def support():
    assert sum(weights.values())==BASE and all(x>0 for x in weights.values())
    assert all(0<x<=acc(i) for i,x in single.items())
    for j in bands:
        assert 4*(j+1)<=min(twice_rho(t,100) for t in (j,j+1))
        for i in range(Z,j+1):
            if pair(i,j):
                assert 4*(i+1)+2*(j+1)<=min(twice_rho(t,100) for t in (j,j+1))
                if i==j:assert j<20

if __name__=='__main__':
    support()
    m=multiplier()
    e=correction()
    a=F('1.032414')*m+e
    b=F('2.00190886')-F('.562152')+a
    assert m<F("3.0975287") and e<F(".1349306")
    assert F("3.0975287")*F("1.032414")+F(".1349306")+F("2.00190886")-F(".562152")<F("4.77262")
    print("Correction, switched cost, final bound",float(e),float(a),float(b))
