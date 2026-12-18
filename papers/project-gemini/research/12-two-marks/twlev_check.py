"""Integer enclosures for a conditional direct estimate with two marked primes."""
from fractions import Fraction as F
m=32000
Q=10**16
B=F(27,4)
M=int(B*m)
A=M//2
assert M==B*m==2*A
def ceil(n,d):
    return -(-n//d)
# Upper sF and lower sf, where F and f have been divided by exp(Euler).
# The recursion alternates so we require both enclosures for both functions.
lo=[2*Q]*(M+1)
hi=lo.copy()
f_lo=[0]*(M+1)
f_hi=f_lo.copy()
for i in range(2*m,M):
    j=i-m
    lo[i+1]=lo[i]+f_lo[j]//(j+1)
    hi[i+1]=hi[i]+ceil(f_hi[j+1],j)
    f_lo[i+1]=f_lo[i]+lo[j]//(j+1)
    f_hi[i+1]=f_hi[i]+ceil(hi[j+1],j)
# H_r(v): r-factor mass with minimum exponent 1/v.
L={1:[0]*m+[Q]*(M+1-m)}
U={1:L[1]}
for r in range(2,7):
    low=[0]*(M+1)
    upp=low.copy()
    for i in range(r*m,M):
        j=i-m
        low[i+1]=low[i]+L[r-1][j]//(j+1)
        upp[i+1]=upp[i]+ceil(U[r-1][j+1],j)
    L[r],U[r]=low,upp
# Correction for r=4, then r=5,6. Ceilings are per cell.
C4=F(sum(ceil(M*U[3][M-i], i*(M-i-1)) for i in range(A,M-3*m)),Q)
C56=F(0)
for r in (5,6):
    D=sum(ceil(M*U[2][i+1]*U[r-2][M-i], Q*i*(M-i-1)) for i in range(2*m,A))
    C56+=F(D-(r-1)*L[r][M],Q)
C=C4+C56
print("Correction terms",float(C4),float(C56),float(C))
def evaluate(th,cap):
    k=int(th*M)
    assert k==th*M and k-A>2*m
    initial=F(M*f_lo[k],k*Q)
    first=F(sum(ceil(M*hi[k-i],i*(k-i-1)) for i in range(m,A)),Q)
    second=F(sum((M*L[2][i]*f_lo[k-i-1])//(Q*(i+1)*(k-i)) for i in range(2*m,A)),Q)
    result=F('2.00190886')-initial+first-second+cap*C
    print("Level, multiplier, initial, first, second, total",*(float(v) for v in (th,cap,initial,first,second,result)))
    return result
if __name__=='__main__':
    assert C4<F('.002196') and C56<F('.030758')
    for theta,cap,target in [
        (F('.874'),F(10,3),'2.498054'),
        (F('.875'),F(10,3),'2.492217'),
        (F('.88'),F(4),'2.485886'),
        (F('.90'),F(10,3),'2.364486')]:
        assert evaluate(theta,cap)<F(target)
    assert F('2.492217')+F('.0077')<F('2.5')
