"""Certificate for eighthmain.tex. Without flags, recomputes both count arrays."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp, sys
den=40000
J=86
if '--reuse' not in sys.argv:
    with TemporaryDirectory() as temp:
        out=Path(temp)/'count'
        sp.run(['g++','-O3','-std=c++17','-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',
                'eighthcount.cpp','-o',out],check=True)
        for flag,name in [('1','eighthhigh.raw'),('0','eighthlow.raw')]:
            result=sp.check_output([out,str(den),flag],text=True)
            assert result.split()==Path(name).read_text().split()
            print('Recomputed',name,flush=True)
def load(name):
    v=[tuple(map(int,z.split())) for z in Path(name).read_text().splitlines()]
    assert [i for i,j in v]==list(range(42)) and min(j for i,j in v)>=0
    return [F(j,2**58) for i,j in v]
hi=load('eighthhigh.raw')
lo=load('eighthlow.raw')
pi=F('3.14159')
a=F('.384977')
b=F('1.976833')
v=F(3,7)
u=F('.655')
z=F(3,5)
gamma=F(8,9)
beta=F('.942809042')
assert beta**2>gamma and u*u>v
assert F('1.976832')+F('.25')*F('1.2')*F('16.14')*v**42/(1-v)<b
assert F('4.75')**2*b*F('1.2')*F('16.14')<40**2
def ex(x):
    y=sum(F(x**i,factorial(i)) for i in range(201))
    return y,y+F(x**201,factorial(201))/(1-F(x,202))
assert 34000<=den
assert 2**40/ex(51)[0]<F(1,10**9)
factor=F('1.392108')
assert factor**2>8*a*b/pi
def R(m):
    return F('1.2')*F(4,3)*F('6.53')*z**(m+1)/(1-z)+40*u**m/(1-u)
# small-factor estimate from eighthlevels, eighthalt and eighthcube
signed=(F("20.871")/den+F(".00000015"))*beta**J/(1-beta)+F(1,10**40)
assert F(943,1000)**2>gamma and 200*F(943,1000)**2000<F(1,10**40)
assert den//4>2000
assert 12*F(8,21)**41/(1-F(8,21))+F(1,10**20)<F(1,10**14)
# Unrestricted r=102, and a separate all-K comparison
c102=F('.214927')
assert F(dict(map(lambda x:map(int,x.split()),Path('eighthunion.raw').read_text().splitlines()))[90],10**9)==F('.125084003')
assert F(8)*a*F('.125084003')*(F('1.976832')*F(209458601087,2**40)+F('.000117'))<pi*c102**2
cavg=F('.206933')
assert 8*a*F('.12024544')*F('.363258')<pi*cavg**2
print("separate absolute coefficient",float(cavg*9*F(8,5)))
def amount(r):
    assert r>=86 and r%2==0
    if r==102:
        return c102
    if r<=100:
        t=sum(lo[:r-J])
    else:
        t=sum(hi[min(41,r-J):])
    q=factor*(t+F(1,10**9)+R(r-42)/(2*b))
    return q if r>100 else q/(1-F(r,den))
def term(r):
    return F(8,5)*gamma**((r-2)//2)*amount(r)
for r in range(86,130,2):
    print(r,float(amount(r)), float(term(r)))
low=sum(term(r) for r in range(86,102,2))
main=term(102)
high=sum(term(r) for r in range(104,128,2))+9*term(128)
bound=signed+low+main+high+F(1,10**14)
print("signed, low, first, high, total",*[float(x) for x in (signed,low,main,high,bound)])
assert cavg*9*F('1.599977')*gamma**50 + F(252,13)*F(8,21)**50 + F(1,10**20)<F('.008253')
assert signed < F('0.000057640')
assert low < F('0.000584547')
assert main < F('0.000952325')
assert high < F('0.001001364')
assert bound < F('0.00259588')
