"""Rank-layer endpoint certificates, run in source directory without -O."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
def upper():
    p=Q(0)
    for i in range(200):
        y=1+Q(i,100)
        for a in [y-1,y]:
            v=1/(1+a/2)
            w=Q(isqrt(10**20*v.numerator//v.denominator)+1,10**10)
            p+=v*max(0,w-Q('.738'))/(1+y)**2/100
    assert p<Q('.10')*Q('.378')
    print('exterior deviation',float(p/Q('.378')))
def verify(lines):
    M=600
    R,D,r=map(Q,['.377','.278','.445'])
    best={}
    lines=list(lines)
    assert len(lines)==2*M
    for idx,line in enumerate(lines):
        e,j,a,b=map(int,line.split())
        assert j==idx%M and e==[738,820][idx//M]
        assert a>=0 and b==2*10*16*16*2*M*1000*10**7
        eta=Q(e,1000)
        m0=Q(j,M);m1=Q(j+1,M)
        def initial(m):
            v=(1-R)**2/3+D*(1-R+D)*(1-m*m)
            U=(D-R/2)*(1-m*m)
            W=R*R/3-D*(R-D)*(1-m*m)
            return Q('.574')-2*v+4*eta*U-2*eta*W/r
        def neg(k):
            return (k*k+k**3/(3*r))/R
        F=neg(R-D+D*m1)+neg(max(0,R-D-D*m0))
        loss=min(initial(m0),initial(m1))-Q('.10')*F-Q(a,b)
        best[e]=min(best.get(e,Q(1)),loss)
    assert best[738]>Q('.0059') and best[820]>Q('.0235')
    print({e:float(z) for e,z in best.items()})
if __name__=='__main__':
    upper()
    with TemporaryDirectory() as d:
        exe=Path(d)/'layer'
        subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=all','eighthlayer.cpp','-o',exe],check=True)
        verify(subprocess.check_output([exe],text=True).splitlines())
