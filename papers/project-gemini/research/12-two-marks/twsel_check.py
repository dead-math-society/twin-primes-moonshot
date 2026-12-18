"""Exact arithmetic and interval certificate for the weighted semiprime bound."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys

def packing():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp).resolve()/'check'
        subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                       '-fno-sanitize-recover=all','twsel_check.cpp','-o',str(exe)],check=True)
        with open('twsel.raw') as cert:
            subprocess.run([str(exe)],stdin=cert,check=True)

@cache
def logbound(x):
    y=(x-1)/(x+1)
    assert 0<=y<=Q(1,2)
    lo=2*sum(y**k/k for k in range(1,33,2))
    return lo,lo+2*y**33/(33*(1-y*y))

scale=10**12
def floor(x):
    return Q((x*scale)//1,scale)

def ceil(x):
    return -floor(-x)

z=Q(155,1000)
level=Q(3,5)
def rectangles(Y,n=4000):
    # Rectangles. The numerator and denominator are increasing.
    assert 0<Y<2
    step=Y/n
    total=0
    for i in range(n):
        a=i*step
        total+=floor(step*logbound(1+a)[0]/(2+a+step))
    return total

@cache
def upgain(d):
    if d==600:return Q(0)
    a=level/z-3
    D=Q(d,1000)
    step=(D-level)/z/8
    # Upper enclosure of the incremental K integral.
    inc=sum(ceil(step*logbound(1+a+(j+1)*step)[1]/(2+a+j*step)) for j in range(8))
    gain=2*(D-level)*(1+K)/(D*level)-2*inc/D
    return max(0,floor(gain))

@cache
def markgain(j,d):
    a,b=Q(j,1000),Q(j+1,1000)
    D=Q(d,1000)
    rho=lambda t:max(level,min((1+t)/2,1-3*t/2))
    hi=max(rho(a),rho(b))
    if D<=hi:return Q(0)
    s=D-a
    assert 2*z<s<4*z
    h=(s/(s-z)-logbound(s/z-1)[1])/s**2
    assert h>0
    return floor(h*(D-hi)*(b-a)/b)

def savings():
    rows=Path('twsel.raw').read_text().splitlines()
    assert len(rows)==276
    upper=sub=0
    for i,row in enumerate(rows):
        index,d,*ds=map(int,row.split())
        assert index==i and len(ds)==105
        w=Q(2,1000-i)
        upper+=floor(w*upgain(d))
        sub+=floor(w*sum(markgain(j,D) for j,D in enumerate(ds,155)))
    print('Upper and marked improvements at 0 to .276',float(upper),float(sub))
    assert upper>Q('.0060899') and sub>Q('.0115209')
    return upper+sub

if __name__=='__main__':
    packing()
    subprocess.run([sys.executable,'twselgain_check.py'],check=True)
    K=rectangles(level/z-3)
    pre=2*logbound(Q(2))[1]*Q('3.133')+Q('.11288')*Q(3,10)*Q('4.168')
    gain=savings()
    print('Gain and semiprime upper cost',float(gain),float(pre-gain))
    assert gain>Q('.01761')
    assert pre-Q('.01761')<Q('4.4668')
