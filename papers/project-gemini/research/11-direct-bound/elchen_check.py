"""Integer triangular certificate for elchen.tex. Only Python 3 is needed."""
from fractions import Fraction as F
from math import factorial

assert 8*12**101*10**49<factorial(101)
assert sum(F(44,5)**k/factorial(k) for k in range(21))>5000
for C,D,goal in [('.4999','.500','.66613'),('.4669','.533','.50109')]:
    C,D=F(C),F(D)
    assert C+D<1 and C<F(1,2)
    density=2/(3*(3*C-1)*(1-C))
    assert 0<density<9
    gain=density*(3*C-1)**2
    print("constant transfer",float(D),float(gain))
    assert gain>F(goal)+F(1,10**49)

def verify(M=6000,Z=10**6):
    assert M%2==0
    m=M//2-2
    assert F(m+1,M)<F('.4999')
    total=0
    for r in (1,2):
        free=[0]+[(6*M+10*i)*Z*M**2//(5*(i+1)*(M-i-1)) for i in range(1,m+1)]
        for j in range(1,m+1):
            for i in range(max(1,M-r-j-m),min(j,M-r-2*j)+1):
                k=M-r-i-j
                assert 1<=i<=j<=k<=m
                multiplicity=6 if i==k else 2 if i==j or j==k else 1
                cap=2*Z*M**3//((i+1)*(j+1)*(k+1)*multiplicity)
                x=min(cap,free[i]//(1+(i==j)+(i==k)),free[j]//(1+(i==j)+(j==k)),
                      free[k]//(1+(j==k)+(i==k)))
                free[i]-=x
                free[j]-=x
                free[k]-=x
                total+=x
        assert min(free)>=0
    return F(total,M*M*Z)

if __name__=='__main__':
    x=verify()
    print("Semiprime transfer", x, float(x))
    assert x==F(2174173334831,1200000000000)
    assert x>F('1.81181')+F(1,10**49)
