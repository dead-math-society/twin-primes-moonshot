"""Integer/rational verification for fifthtail.tex, Python >=3.8 and g++."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_call, check_output

P=[Q(a,10000) for a in [16089,-28764,41772,-33153,10469]]

def verify_grid(output):
    # Bound P' on subintervals by termwise monotonicity.
    for i in range(500):
        assert sum(k*c*Q(i+(c>0),500)**(k-1) for k,c in enumerate(P) if k)<0
    bounds=list(map(int,output.split()))
    n=len(bounds)
    assert n==590
    slack=min(sum(c*Q(i,n)**k for k,c in enumerate(P))-Q(b,10**8)
              for i,b in enumerate(bounds,1))
    print("Polynomial slack", float(slack))
    assert slack>Q('.00019')

# Bound log 2 and sqrt(2), with precision much higher than needed.
S=10**35
def down(r):
    return Q(r*S//1,S)
def up(r):
    return -down(-r)
loglo=sum(Q(2,(2*j+1)*3**(2*j+1)) for j in range(50))
loghi=loglo+Q(3,3**101)
rt=Q(isqrt(2*S*S),S)
assert rt**2<2<(rt+Q(1,S))**2

def poly(z,n,rounder):
    a=b=Q(1)
    for k in range(1,n):
        a=rounder(a*z/k)
        b+=a
    return b
def moment(p):
    L=[Q(1)]
    U=L.copy()
    lo=[None]
    hi=lo.copy()
    a=Q(3,2)
    for n in range(1,161):
        # 2^(-3n/2)
        # Need relative precision for this factor, so use exact fractions.
        ll=1/(2*rt+Q(2,S))**n
        uu=1/(2*rt)**n
        n0=down(1-uu*poly(a*n*up(loghi),n,up)
                 +ll*(a/(a+p))**n*poly((a+p)*n*down(loglo),n,down))
        n1=up(1-ll*poly(a*n*down(loglo),n,down)
                 +uu*(a/(a+p))**n*poly((a+p)*n*up(loghi),n,up))
        assert 0<n0<=n1
        lo.append(n0)
        hi.append(n1)
        L.append(down(sum(L[n-i]*lo[i] for i in range(1,n+1))/n))
        U.append(up(sum(U[n-i]*hi[i] for i in range(1,n+1))/n))
    return L,U

if __name__=='__main__':
    moments=[moment(Q(1,2)+k) for k in range(len(P))]
    for n in [70,76]:
        unweighted=moments[0][1][n]
        weighted=sum(c*m[int(c>0)][n-7] for c,m in zip(P,moments))
        print(n,float(unweighted),float(weighted))
        assert unweighted < Q('0.41125' if n==70 else '0.40268')
        assert weighted < Q('0.38414' if n==70 else '0.37634')
    for i in range(5000):
        assert sum((2*k+1)*c*Q(i+(c<0),5000)**k for k,c in enumerate(P))>0
    ZU=ZW=Q(0)
    for n in range(76,161,2):
        unweighted=moments[0][1][n]
        weighted=sum(c*m[int(c>0)][n-7] for c,m in zip(P,moments))
        if n%10==0: print(n,float(unweighted),float(weighted))
        ZU+=unweighted*Q(8,9)**((n-76)//2)*(Q(1,9) if n<160 else 1)
        ZW+=weighted*Q(8,9)**((n-76)//2)*(Q(1,9) if n<160 else 1)
    print('weighted',float(ZU),float(ZW))
    assert ZU<Q('.38563863') and ZW<Q('.36074944')
    with TemporaryDirectory(dir='.') as td:
        exe=Path(td).absolute()/'check'
        check_call(['g++','-std=c++17','-O3','fifthtail_check.cpp','-o',exe])
        verify_grid(check_output([exe]))
