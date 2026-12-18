"""Integer upper certificate for the T and semiprime inequality."""
from fractions import Fraction as Q
D=28000
H=3*D//40
B=6*D//25
T=4*D//7
A=Q(2,3)
M=10**13
assert Q(H,D)==Q(3,40) and Q(B,D)==Q(6,25) and Q(T,D)==Q(4,7)
def ceil(a,b):
    return (a+b-1)//b
def up(x):
    return ceil(M*x.numerator,x.denominator)
def logub(x):
    z=(x-1)/(x+1)
    assert abs(z)<=Q(1,3)
    return up(2*sum(z**j/j for j in range(1,41,2))+2*abs(z)**41/(1-z*z))
# Bounds on s F_0 and s f_0 respectively at s=i/H.
FL=[2*M]*(T+1)
FU=FL.copy()
fL=[0]*(T+1)
fU=fL.copy()
for i in range(2*H+1,T+1):
    fL[i]=fL[i-1]+FL[i-H-1]//(i-H)
    fU[i]=fU[i-1]+ceil(FU[i-H],i-H-1)
    if i>3*H:
        FL[i]=FL[i-1]+fL[i-H-1]//(i-H)
        FU[i]=FU[i-1]+ceil(fU[i-H],i-H-1)
small=4*logub(Q(T,T-H))
balance=ceil(4*(4*logub(Q(4,3))+2*logub(Q(2,3))),3)
base=ceil(2*D*FU[T],3*T)
sub=0
for u in range(H,B):
    sub+=(2*D-6*(u+1))*fL[T-u-1]//(3*(u+1)*(T-u-1))
C=[max(0,max(ceil((4*D*(r-1)-6*s*r)*M,3*D*r*(r-1)) for r in range(2,14))) for s in range(2*B+1)]
Fbound=[0]*(T+1)
for d in range(3,T+1):
    Fbound[d]=ceil(D*FU[d],d-2)
pairs=0
for u in range(H,B):
    for v in range(u,B):
        s=u+v
        d=(T if s+u+3<=T else D//2)-s
        pairs+=ceil(C[s]*Fbound[d],M*u*v*(2 if u==v else 1))
total=small+balance+base-sub+pairs
print("Scale",M)
for name in ('small','balance','base','sub','pairs','total'):
    print(name,globals()[name])
assert total*10000 < 36172*M
