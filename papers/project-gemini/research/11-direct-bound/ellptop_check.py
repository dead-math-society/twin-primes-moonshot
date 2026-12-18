"""Exact check of the polynomial for marks of exponent > 13/1000."""
from math import comb, prod
from pathlib import Path

SCALE = 10**24

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def patterns(weights,remainder):
    """Nonnegative vectors with scalar product strictly below remainder."""
    if not weights:
        yield ()
        return
    for n in range((remainder-1)//weights[0]+1):
        for t in patterns(weights[1:],remainder-n*weights[0]):
            yield (n,)+t

def check():
    edges = (990,495,330,165,90,26)
    upper,lower = edges[:-1],edges[1:]
    polynomial = {}
    rows = Path(__file__).with_name('ellptop.raw').read_text().splitlines()
    for row in rows:
        *indices,numerator = map(int,row.split())
        idx = tuple(indices)
        assert len(idx)==len(upper) and min(idx)>=0 and idx not in polynomial
        assert 0<dot(upper,idx)<=990
        polynomial[idx] = numerator
    seen=odd=maximum=0
    for n in patterns(lower,2000):
        seen+=1
        val = sum(c*prod(comb(u,k) for u,k in zip(n,idx))
                  for idx,c in polynomial.items())
        maximum=max(maximum,val)
        assert 0<=val<=3*SCALE
        for j in range(3):
            r=sum(n)+j
            if (r>=3 and r%2 and dot(lower,n)+990*j<2000
                and dot(upper,n)+2000*j>=2000):
                assert val>=SCALE
                odd+=1
    print("top terms, patterns, odd tests, maximum numerator",len(rows),seen,odd,maximum)

if __name__=='__main__':
    check()
