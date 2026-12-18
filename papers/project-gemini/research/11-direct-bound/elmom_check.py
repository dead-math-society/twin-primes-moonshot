"""Rational threshold and profile checks in elmom.tex."""
from fractions import Fraction as F

def profile(u,v):
    return max(1-4*u,0)**2*(1+(8-v)*u)

eps=F('.00190886')
for target,value in [('2.5','-1.49809114'),('1.989','-.98709114')]:
    assert 1+eps-F(value)==F(target)
    print("Composite correlation threshold for",target,":",value)
a=F('.09')
x=1-2*profile(a,1)+profile(2*a,1)
assert x==F('-.158112')
print('Triple profile',float(x))

# Larger-prime polynomial in the product comparison.
from math import comb, prod
from pathlib import Path
def profiles(edges,budget):
    if not edges:
        yield ()
        return
    for i in range((budget-1)//edges[0]+1):
        for suffix in profiles(edges[1:],budget-i*edges[0]):
            yield (i,)+suffix

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

U=(1000,500,333,166,83)
V=(500,333,166,83,26)
Z=10**24
terms={}
for row in Path(__file__).with_name('elmom.raw').read_text().splitlines():
    *k,c=map(int,row.split())
    assert len(k)==5 and min(k)>=0 and 0<dot(k,U)<=1000
    assert tuple(k) not in terms
    terms[tuple(k)]=c
seen=0
maximum=0
for n in profiles(V,2000):
    value=sum(c*prod(comb(a,b) for a,b in zip(n,k)) for k,c in terms.items())
    seen+=1
    maximum=max(maximum,value)
    assert 0<=value<=3145*Z//1000
    if sum(n)>0:
        assert value>=561*Z//1000
    for j in [0,1]:
        if sum(n)+j>=3 and (sum(n)+j)%2 and dot(n,V)+1000*j<2000 and dot(n,U)+2000*j>=2000:
            assert value>=Z
print("Polynomial terms, patterns, maximum",len(terms),seen,float(F(maximum,Z)))
c=F('.58')
assert 1+c-c*(F('3.145')+F(14,11))>=-1
assert 1+c-c*F('.561')<F('1.255') and F('1.255')**2<1+c
assert 2+c-F('1.255')*F('.03')-F(1,10**20)>F('2.54')
