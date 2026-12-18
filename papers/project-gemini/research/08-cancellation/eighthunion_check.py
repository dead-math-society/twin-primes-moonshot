"""Numerical certificate for eighthunion.tex. Use Python 3 without -O."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp

def verify_holes():
    # Lower bound on the potential and upper bound on the energy.
    a=F(37,100)
    def powers(t,p):
        q=t**(-p)
        y=isqrt((10**20*q.numerator)//q.denominator)
        return F(y,10**10),F(y+1,10**10)
    def potential(t,upper):
        return (a/2*sum(powers(z,7)[upper] for z in [1+t,2-t])+
            (1-a)*F(2,5)*(2-sum(powers(z,5)[1-upper] for z in [1+t,2-t])))
    M=2000
    p=min(potential(F(i,M),0) for i in range(M//2+1))-F(13,20*M)
    avg=F(2,5)*(a*(1-powers(F(2),5)[0])+(1-a)*(2-F(4,3)*(1-powers(F(2),3)[0])))
    E=a*potential(F(0),1)+(1-a)*avg
    assert p>F('.406') and E<F('.409') and p*p/E>F('.4')
    assert F(1,49152**2)<F('0.00000001')
    print("Complement potential > .406, energy < .409")

target=[12505735, 12467591, 12430081, 12393202, 12356924, 12321246, 12286138, 12251603, 12217609, 12184163, 12151231, 12118823, 12086906, 12055492, 12024544, 11994080, 11964062, 11934510, 11905384, 11876708, 11848439, 11820606, 11793163, 11766144, 11739498]

def verify():
    verify_holes()
    with TemporaryDirectory() as tmp:
        def build(name):
            output=Path(tmp)/name
            sp.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=all',name+'.cpp','-o',output],check=True)
            return output
        pos,maincalc=build('eighthunion_pos'),build('eighthunion_check')
        table=Path('eighthrank2.txt').read_text()
        assert len(table.split())==400
        inp=sp.check_output([pos],input=table,text=True)
        out=sp.check_output([maincalc],input=inp,text=True)
    pts={int(k):F(int(v),10**9) for k,v in map(str.split,out.strip().splitlines())}
    assert sorted(pts)==list(range(76,161))
    assert out.split()==Path('eighthunion.raw').read_text().split()
    ans={160:pts[160]}
    for k in reversed(range(76,160)):
        ans[k]=(pts[k]+8*ans[min(k+2,160)])/9
    for k in range(76,101):
        bound=-(-ans[k]*10**8//1)
        assert bound<=target[k-76]
        print(k, '0.%08d'%bound)
if __name__=='__main__': verify()
