"""Rational bounds for the bare sign correlation at gap two."""
from math import factorial, prod
from collections import Counter
from fractions import Fraction as F
from functools import cache
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

def run():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'groups'
        subprocess.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow',
            '-fno-sanitize-recover=all','thnew_check.cpp','-o',str(exe)],check=True)
        return subprocess.check_output([str(exe)], text=True)

Y=10**16
H=100
def ceil(x,y):return -(-x//y)

@cache
def logs(d,t):
    # Positive part of log(d/t-2).
    if d<=3*t:return 0,0
    a,b=d-3*t,d-t
    assert 0<2*a<b
    u=a*Y//b
    v=ceil(a*Y,b)
    lo=hi=0
    for j in range(1,47,2):
        lo+=2*u//j
        hi+=ceil(2*v,j)
        u=u*a*a//(b*b)
        v=ceil(v*a*a,b*b)
    return lo,hi+ceil(2*v*b*b,47*(b*b-a*a))

@cache
def interval(t,d):
    lo=hi=0
    d*=H
    for x in range(t*H,(t+1)*H):
        lo+=2*1000*H*logs(d,x+1)[0]//((x+1)*(d-x-1))
        hi+=ceil(2*1000*H*logs(d,x)[1],x*(d-x))
    return lo,hi

def tables(text):
    rows=[list(map(int,r.split())) for r in text.splitlines()]
    assert list(map(len,rows))==[180,68]+[34]*90
    assert all(600<=d<=624 for r in rows for d in r)
    print("Improved entries",sum(d>600 for r in rows for d in r))
    def cost(*indices):
        p=[i-220 for i in indices if i<400]
        d=max((rows[0][i] for i in p),default=600)
        z=ceil(2000*Y,d)
        for t in range(140,208):
            w=max([d,rows[1][t-140]]+[rows[2+i//2][(t-140)//2] for i in p])
            if w>d:z-=max(0,interval(t,w)[0]-interval(t,d)[1])
        assert z>0
        return z
    return cost

def mass(cell,M):
    r=len(cell)
    k=M-sum(cell)
    assert 1<=k<r
    vol=(4 if (r,k)==(4,2) else 1)
    num=M*vol*prod((i+1)*r-k for i in cell)
    den=factorial(r-1)*prod(r*i*(i+1) for i in cell)*prod(factorial(m) for m in Counter(cell).values())
    return num,den
def calc(text):
    cost=tables(text)
    semi=tri=bad=quad=0
    for i in range(220,500):
        n,d=mass((i,999-i),1000)
        semi+=ceil(cost(i)*n,d)
    for i in range(220,334):
        for j in range(i,(1000-i)//2+1):
            for k in (998-i-j,999-i-j):
                if k<j:continue
                n,d=mass((i,j,k),1000)
                w=ceil(cost(i,j,k)*n,d)
                tri+=w
                if k>=500:bad+=w
    M=200
    for i in range(44,51):
        for j in range(i,(M-i)//3+1):
            for k in range(j,(M-i-j)//2+1):
                for h in range(1,4):
                    l=M-i-j-k-h
                    if l<k:continue
                    n,d=mass((i,j,k,l),M)
                    quad+=ceil(10*Y*n,3*d)
    V=F(semi+tri+quad,Y)
    B=F(bad+quad,Y)
    L=F('1.18884')+4*F(logs(210,66)[0],Y) # 210/66 - 2 = 78/66
    print("S, C, bad part of C, D",*(w/Y for w in (semi,tri,bad,quad)))
    print("L, V, B, gain",*(float(w) for w in (L,V,B,3*L-V-4*B)))
    assert all(F(w,Y)<F(b) for w,b in zip((semi,tri,bad,quad),
        ('4.167096','.926667','.098938','.010416')))
    assert L>F('1.857056') and V<F('5.10418') and B<F('.109354')
    L,V,B=F('1.857056'),F('5.10418'),F('.109354')
    assert 3*L-V-4*B==F('.029572')
    for a,result in [('1','.007393'),('.997','.01484'),('.79','.38079'),('.67','.42168')]:
        a=F(a)
        t=a**3
        gain=(2*t+t*t)*L-t*t*V-2*(t+t*a)*B
        assert gain >= F(result)*(1+t)**2
        if a==F('.79'): assert gain-F('.8194')>F('.01318')*(1+t)**2
        print("s, t, gain, consequence at zero",float(a),float(t),float(gain),float(gain/(1+t)**2))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    calc(run())
