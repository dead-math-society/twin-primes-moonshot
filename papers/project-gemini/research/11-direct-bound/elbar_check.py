"""Rational checks for the signed model. Includes the two polynomial checks."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import subprocess
import sys
for file in ('ellptop_check.py','elbartail_check.py'):
    subprocess.run([sys.executable,Path(__file__).with_name(file)],check=True)
M=3+F(14,11)
c=2/(M-1)
assert c==F(11,18)
assert 1+c-c*M==-1
assert F('.504')+max(F('.495'),F(182,375))==F('.999')
pi,sq2=F(314,100),F(1415,1000)
assert sq2**2>2
gamma=F('.577')
A=F(3,2)**100/factorial(100)/F('99.5')
A+=F(2,3)*(1+4*F(3,5)**101)/sum((3*gamma/2)**i/factorial(i) for i in range(12))
B=4*sq2/(3*pi)*F(32,3)*(1+F(3,4*99))**2
assert A<F('.283') and B<F('6.51')
assert (9*F(8,9)**50)**2*7*F('.283')*F('6.51')/(3*pi)<F('.03')**2
assert 8*F(22,7)**100/factorial(102)<F(1,10**20)
assert 9*F(8,9)**50*F('.222705')<F('.00556')
for tail,barrier in [('.03','2.57'),('.00556','2.60')]:
    bound=2+c-(1+c/2)*(F(tail)+F(1,10**20))
    print('Signed model lower bound with absolute tail',tail,float(bound))
    assert bound>F(barrier)
