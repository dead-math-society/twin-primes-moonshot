"""Certificate for ninthmain.tex. Without flags, recomputes both count arrays."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp, sys
if not __debug__:
    raise SystemExit('Enable Python assertions.')
def audit(exe):
    # Count prefixes ending at each index by partial sums up to each barrier.
    # Group failures by first crossing. All denominators are powers of two.
    from itertools import accumulate
    lines=sp.check_output([exe,'--audit'],text=True).splitlines()
    N,B,m=map(int,lines[0].split())
    assert (N,m)==(2048,64) and len(lines)==m+1
    assert 2*(N-1)**(2*B)<N**(2*B)
    assert 2*(N-1)**(2*B-2)>=N**(2*B-2)
    q=(N-1)**3
    numer=1
    path=[1]
    step=(N**3-q)*q**B
    term=q**(B+1)
    for i in range(1,m+1):
        j,lo,hi=map(int,lines[i].split())
        numer=(numer<<(33*(B+1)))-sum(path)*term
        bits=33*i*(B+1)
        assert j==i and (lo<<bits) <= numer*(2**57) <= (hi<<bits)
        if i<m:
            term*=step
            path=list(accumulate(path+[0]*B))
    print('Verified all 64 survival boundaries by counting first crossings.',flush=True)

den=2250
J=89
if '--reuse' not in sys.argv:
    with TemporaryDirectory() as temp:
        out=Path(temp)/'count'
        sp.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',
                'ninthcount.cpp','-o',out],check=True)
        audit(out)
        for flag,name in [('1','ninthhigh.raw'),('0','ninthlow.raw')]:
            result=sp.check_output([out,str(den),flag],text=True)
            assert result.split()==Path(name).read_text().split()
            print('Recomputed',name,flush=True)
def load(name):
    v=[tuple(map(int,z.split())) for z in Path(name).read_text().splitlines()]
    assert [i for i,j in v]==list(range(38)) and min(j for i,j in v)>=0
    return [F(j,2**57) for i,j in v]
hi=load('ninthhigh.raw')
lo=load('ninthlow.raw')
pi=F('3.14159')
a=F('.384977')
b=F('1.976833')
v=F(3,7)
u=F('.655')
z=F(3,5)
gamma=F(8,9)
beta=F('.942809042')
assert beta**2>gamma and u*u>v
assert F('1.976832')+F('.25')*F('1.2')*F('16.14')*v**24/(1-v)<b
assert b*F('1.2')*F('16.14')/4<F('3.1')**2
assert 2000<=den
assert 25/sum(F(24**i,factorial(i)) for i in range(101))<F(1,10**9)
factor=F('1.392108')
assert factor**2>8*a*b/pi
def R(m):
    return sum(F('1.2')*F(4,3)*F('6.53')*z**(m+64-l)+
               F('3.1')*u**(m+63-l)*(F('2.5')+96*(l<36)+16388*z**l)
               for l in range(64))
signed=(F("1.052")/den+F(".00000031"))*beta**J/(1-beta)+F(1,10**40)
assert 200*beta**2000<F(1,10**40) and den*250>2000
assert 12*F(8,21)**44/(1-F(8,21))+F(1,10**20)<F(1,10**14)
def amount(r):
    assert r>=90 and r%2==0
    t=sum(lo[:r-J]) if r<=100 else sum(hi[min(37,r-J):])
    q=factor*(t+F(1,10**9)+R(r-66)/(2*b))
    return q if r>100 else q/(1-F(r,den))
def term(r):
    return F(8,5)*gamma**((r-2)//2)*amount(r)
for r in range(90,128,2):
    print(r,float(amount(r)),float(term(r)))
low=sum(term(r) for r in range(90,102,2))
main=term(102)
high=sum(term(r) for r in range(104,126,2))+9*term(126)
bound=signed+low+main+high+F(1,10**14)
print("signed, low, first, high, total",*[float(x) for x in (signed,low,main,high,bound)])
alt=bound+F(".465")/den*beta**J/(1-beta)
print("Maynard alone",float(alt))
tops=list(map(F,['.0000433019','.0008754778','.0006447615','.0003453161']))
assert all(v<t for v,t in zip((signed,low,main,high),tops))
eps=F('.00190886')
assert bound<sum(tops)+F(1,10**14)<eps
assert alt<F('.00192799')
assert 2-eps==F('1.99809114')
assert F('.011')-eps==F('.00909114') and F('.011')+eps==F('.01290886')
assert 2+eps-F('.01332')==F('1.98858886')
assert 2+eps+F('.000001')-F('.013')==F('1.98890986')
