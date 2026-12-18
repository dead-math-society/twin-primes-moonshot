"""Certificate for seven-step smoothing of symmetric unions.

Python 3.8+, g++; uses fifthtail_check.cpp to certify the seven averages.
Import table() directly to obtain bounds without rebuilding the averages.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory
from functools import lru_cache

# Seven upper bounds m_j in units of 10^(-8), j=0,...,6.
AVG=(100272716,80170753,75121131,71928948,69454602,67397389,65626093)

def verify_averages():
    src=Path(__file__).with_name('fifthtail_check.cpp').read_text()
    key='const I m=up(sum,n);'
    assert src.count(key)==1
    src=src.replace(key,key+' cout << m << endl;')
    with TemporaryDirectory(dir='.') as tmp:
        f=Path(tmp).absolute()/'average.cpp'
        f.write_text(src)
        exe=f.with_suffix('')
        check_call(['g++','-std=c++17','-O3',f,'-o',exe])
        result=tuple(map(int,check_output([exe]).split()))
        assert result[:7]==AVG

def polynomial(d):
    return (16089+d*(-28764+d*(41772+d*(-33153+d*10469))))/10000

def ceil(a,b):
    return -(-a//b)

@lru_cache(None)
def table():
    """For each (d,c) returned, P(s)-rho_7(s)>=c for all 0<s<=d."""
    M=2**17
    S=10**13
    lo=isqrt(2*S*S)
    # Upper bound at right endpoint for increasing
    # d^(-1/2) - (sqrt(2)/4)d^(-2) on [1/2,1].
    a=[0]*(M+1)
    for i in range(M//2+1,M+1):
        a[i]=isqrt(S*S*M//i)+1-(lo*M*M)//(4*i*i)
    assert min(a)>=0
    # At index i store the bound over [(i-1)/M,i/M].
    q=[0]*(M+1)
    for mj in AVG:
        sums=[0]*(M+1)
        for i in range(1,M+1):
            sums[i]=sums[i-1]+(2*i-1)*q[i]
        new=[0]*(M+1)
        assert sums[2]==0
        for i in range(2,M+1):
            new[i]=ceil(a[i]*mj,10**8)+ceil(3*(lo+1)*sums[min(2*i,M)],16*S*(i-1)**2)
        q=new
    # Piecewise table. Each cell bound uses the decreasing polynomial at
    # its right endpoint and the certified enclosure of rho above.
    edges=[Q(1,128)]
    for j in range(7,0,-1):
        edges.extend(Q(c,16*2**j) for c in range(17,33))
    assert edges[-1]==1
    out=[]
    u=2*S
    pos=0
    for d in edges:
        assert (d*M).denominator==1
        stop=int(d*M)
        # P right endpoint evaluated by integer arithmetic.
        for i in range(pos+1,stop+1):
            num=16089*M**4+i*(-28764*M**3+i*(41772*M**2+i*(-33153*M+i*10469)))
            u=min(u,(S*num)//(10000*M**4)-q[i])
        pos=stop
        assert u>0
        out.append((d,Q(u//10**7,10**6)))
    return tuple(out)

if __name__=='__main__':
    for d,c in table():
        print(d,c)
    verify_averages()
    print('Seven reset averages certified.')
