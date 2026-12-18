"""Rational enclosures for the three-mark bound.  All arithmetic checks are exact."""
from fractions import Fraction as F
from array import array
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
b=F(7,50)
u=F(53,100)
B=1/b
m=210000
M=int(m*B)
Q=10**15
A=M//2
T=int(M*u)
assert M==m*B==2*A and T==M*u and 2*(1-u)+b>1
def ceil(n,d):
    return -(-n//d)
def ar(k=0):
    return array('q',[k])*(M+1)

def tables():
    # U=sF and V=sf in the normalisation where U=2 through s=3.
    D,E=ar(2*Q),ar(2*Q)
    H,J=ar(),ar()
    for i in range(2*m,M):
        j=i-m
        D[i+1]=D[i]+H[j]//(j+1)
        E[i+1]=E[i]+ceil(J[j+1],j)
        H[i+1]=H[i]+D[j]//(j+1)
        J[i+1]=J[i]+ceil(E[j+1],j)
    low={1:array('q',[0])*m+array('q',[Q])*(M+1-m)}
    up={1:low[1]}
    for r in range(2,6):
        L=low[r]=ar()
        U=up[r]=ar()
        for i in range(r*m,M):
            j=i-m
            L[i+1]=L[i]+low[r-1][j]//(j+1)
            U[i+1]=U[i]+ceil(up[r-1][j+1],j)
    return H,E,low,up

def correction(low,up):
    # Integral of pair count minus triple count, minus four units of mass.
    first=sum(ceil(M*up[2][i+1]*up[3][M-i],Q*i*(M-i-1)) for i in range(2*m,M-T))
    last=sum(M*low[2][i]*low[3][M-i-1]//(Q*(i+1)*(M-i)) for i in range(A,M-3*m))
    direct=first-last-4*low[5][M]
    # Correction at a star. Units for x and y are 1/n.
    n=10000
    z=int(n*b); v=int(n*(1-u))
    assert z==n*b and v==n*(1-u)
    star4=star3=0
    for i in range(n//4,n-4*z):
        # Outer variable x in [i,i+1]/n. H = max(b,.5-x), L=max(b,1-u-x).
        hi=max(z,n//2-i)
        lo=max(z,n//2-i-1)
        g=max(z,v-i-1)
        if n-i<4*lo:continue
        star4+=ceil(2*n*up[4][ceil((n-i)*m,lo)],i*(n-i-1))
        for j in range(g,hi):
            if n-i-j<3*lo:continue
            star3+=ceil(n*up[3][ceil((n-i-j)*m,lo)],i*j*(n-i-j-2))
    print("Signed, full star, partial star, total",*(v/Q for v in (direct,star4,star3,direct+star4+star3)))
    return F(direct+star4+star3,Q)

def maincost(theta,H,E,low,up):
    k=int(theta*M)
    assert k==theta*M and k-T>2*m
    a=F(M*H[k],k*Q)
    x=F(sum(ceil(M*E[k-i],i*(k-i-1)) for i in range(m,A)),Q)
    y=F(sum(M*low[2][i]*H[k-i-1]//(Q*(i+1)*(k-i)) for i in range(2*m,A)),Q)
    z=F(sum(ceil(M*up[3][i+1]*E[k-i],Q*i*(k-i-1)) for i in range(3*m,T)),Q)
    print('Level, initial, single, pair, triple, net',*(float(v) for v in (theta,a,x,y,z,-a+x-y+z)))
    return -a+x-y+z


def missing(theta,low,up):
    k=int(theta*M)
    # U(s) >= 2 suffices for the subtracted cost.
    # The old marked-prime threshold is 4/27.
    lost=charge=0
    for i in range(4*M//9,T):
        j=i*27*m//(4*M)
        l=ceil((i+1)*27*m,4*M)
        lost+=M*low[3][j]*(2*Q)//(Q*(i+1)*(k-i))
        cofactor=(Q if i<A else 0)+up[2][M-i]+up[3][M-i]
        charge+=ceil(M*up[3][l]*cofactor,Q*i*(M-i-1))
    print('Missing weight and correction',lost/Q,charge/Q)
    return F(10*charge-3*lost,3*Q)


def grouped():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'check'
        subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=all','thlev_check.cpp','-o',str(exe)],check=True)
        out=subprocess.check_output([str(exe)],text=True)
    count,used,gain=map(int,out.split())
    print('All cells, contributing cells, gain',count,used,gain/Q)
    assert F(gain,Q)>F('.00385965')

if __name__=='__main__':
    if not __debug__: raise SystemExit("Enable assertions.")
    grouped()
    H,E,low,up=tables()
    C=correction(low,up)
    assert C<F('.03958878')
    for v,target,restricted in [
        ('.8703','2.499973',None),
        ('.8724','2.488498','2.499821'),
        ('.874','2.479937','2.491347'),
        ('.875','2.474665','2.486129'),
        ('.876','2.469452',None),
        ('.88','2.449190','2.460920')]:
        cost=F('2.00190886')+maincost(F(v),H,E,low,up)
        base=cost+F(10,3)*C-F('.00385965')
        print('Result grouped, classical',float(base),float(cost+4*C))
        assert base<F(target)
        if v=='.876':assert cost+4*C<F('2.499704')
        if restricted:
            result=base+missing(F(v),low,up)
            print('Restricted result',float(result))
            assert result<F(restricted)
