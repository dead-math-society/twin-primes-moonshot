"""Rational Bernstein certificate for the two-band Chebyshev polynomial."""
from fractions import Fraction as F
from math import comb, factorial, lcm

A = [
    [30693, -2061749, -1017602, 745304, -104054, 46815, -266, 85],
    [1993321, 1119399, -2016086, -1136454, 639962, -13434, 5024],
    [254616, -5548771, -2303016, 1700823, -141446, 63478],
    [2085776, -216067, -294759, -794295, 445578],
    [856945, -8730183, -2508956, 1876607],
    [-4109604, -4226718, 4742146],
    [-1483448, 6657390],
    [2002747],
]
b=F(13,1000)
c=F('1.1058152')
d=F('1.4456545')
for q,t in ((16,c),(64,d)):
    assert sum((q*b)**i/factorial(2*i) for i in range(9)) > t
assert 28*b*F(4,3) < F('.486')
assert all(len(r)==8-i for i,r in enumerate(A))

def controls(x=None):
    # T_i(x) when x is specified, degree 7 Bernstein controls for T_i(2z-1) otherwise.
    first,slope,deg=(F(-1),F(2),7) if x is None else (x,F(0),0)
    vec=([first,slope]+[F(0)]*6) if deg else [first]
    pol=[[F(1)]+[F(0)]*deg,vec]
    for i in range(2,8):
        pol.append([2*(first*v+(slope*pol[-1][k-1] if k else 0))-pol[-2][k]
                    for k,v in enumerate(pol[-1])])
    return [[sum(F(comb(i,k),comb(deg,k))*z for k,z in enumerate(p[:i+1]))
             for p in pol] for i in range(deg+1)]

def net(x=None,y=None):
    return [[sum(a*u[i]*v[j] for i,row in enumerate(A) for j,a in enumerate(row))
             for v in controls(y)] for u in controls(x)]

def split(row):
    # Integer de Casteljau at the midpoint, both outputs scaled by 2^7.
    assert len(row)==8
    a,b=[],[]
    while row:
        a.append(row[0]<<(len(row)-1))
        b.append(row[-1]<<(len(row)-1))
        row=[x+y for x,y in zip(row,row[1:])]
    return a,b[::-1]

def check(grid,limit,depth=0):
    if max(max(map(abs,row)) for row in grid)<=limit:
        return 1
    assert depth<24
    if len(grid)>1:
        grid=list(zip(*grid))
    left,right=zip(*(split(r) for r in grid))
    return check(left,limit<<7,depth+1)+check(right,limit<<7,depth+1)

denom=net(c,d)[0][0]
assert denom>0
for x,y in [(None,None),(c,None),(None,d)]:
    grid=net(x,y)
    scale=lcm(*(q.denominator for row in grid for q in row))
    # Integer controls for scale*P. The bound is rounded down.
    ints=[[int(q*scale) for q in row] for row in grid]
    leaves=check(ints,(F(3,25)*denom*scale)//1)
    print("Tail polynomial verified",x,y,leaves)
