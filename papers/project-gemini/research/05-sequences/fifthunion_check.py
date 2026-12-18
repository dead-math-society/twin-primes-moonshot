"""Exact verification of the overlap saving. Run fifthsmooth_check.py separately."""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_call, check_output
from fifthsmooth_check import table
N,J,S=4096,24,10**10
pairs=iter(table())
b,c=next(pairs)
data=[]
for i in range(J*N+1):
    d=Q(N+i%N,N*2**(J-i//N))
    while d>b:
        b,c=next(pairs)
    data.append(str(int(c*S)))
with TemporaryDirectory(dir='.') as tmp:
    exe=Path(tmp).absolute()/'union'
    check_call(['g++','-std=c++17','-O3','-ftrapv','fifthunion_check.cpp','-o',exe])
    out=check_output([exe],input=(' '.join(data)).encode()).decode().splitlines()
assert len(out)==43
low=Q(0)
for i,line in enumerate(out):
    n,g=map(int,line.split())
    assert n==76+2*i
    if i%5==0: print(n, g/S)
    low+=Q(g,S)*Q(8,9)**i*(Q(1,9) if i<42 else 1)
print('Average overlap saving at K=100 exceeds',low.numerator*10**9//low.denominator/10**9)
print('Lowest individual bound',min(int(line.split()[1]) for line in out)/S)

assert low>Q('.03210939') and min(int(row.split()[1]) for row in out)>S*Q('.03084')
