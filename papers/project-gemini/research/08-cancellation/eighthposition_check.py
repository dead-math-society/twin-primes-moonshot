"""Certify the independent signed-position bounds. Run from the source directory."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import check_call,check_output
from tempfile import TemporaryDirectory

with TemporaryDirectory(dir='.') as tmp:
    exe=Path(tmp).absolute()/'signed'
    check_call(['g++','-std=c++17','-O3','-ftrapv','sixthoptimal_check.cpp','-o',exe])
    lines=check_output([exe]).decode().splitlines()
a={k:F(q,2**40) for k,q in (map(int,s.split()) for s in lines)}
assert sorted(a)==list(range(76,161))
assert a[76]<=F(218576677269,2**40)
bounds=[19040754,18987928,18935919,18884729,18834316,18784684,18735792,18687647,18640206,18593482,18547429,18502065,18457340,18413278,18369827,18327015,18284787,18243176,18202124,18161670,18121750,18082412,18043584,18005324,17967553]
for k in range(76,101):
    i0=(161-k)//2
    b=F(8,9)**i0*a[160]+sum(F(8,9)**i*a[k+2*i]/9 for i in range(i0))
    n=-(-b*10**8//1)
    print(k,f'0.{n:08d}')
    assert n<=bounds[k-76]
assert a[90]<=F(209458601087,2**40)
