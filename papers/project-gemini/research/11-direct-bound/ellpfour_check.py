"""Rational lower bound for quartic gain and upper bound for small semi projection."""
from fractions import Fraction as F
def gain4(C=3749,K=3751,N=10000):
    # X=2a-s,Y=2z-(1-s), restrict both nonnegative and s<=1/2.
    W=10**15
    total=0
    for i in range(K,N//2):
        c=N-i
        H=N-2*K
        B=min(H,2*C-c)
        assert 0<B<c and H<i and H<=2*C-i-1
        # lower bound the inner integral by left rectangles
        prefix=[0]
        for j in range(B):
            prefix.append(prefix[-1]+W//(c*c-j*j))
        for k in range(H):
            length=min(B,H-k-1)
            total+=prefix[length]//((i+1)**2-k*k)
    return F(31*N*total,5*W)

def small(N=320):
    # outer boxes on v and b. Use the enlarged K=C=3/8 region.
    C=3*N//8
    lo=N//16
    assert N%16==0
    W=10**14
    prefix=[0]*(C+1)
    for j in range(lo,C):
        prefix[j+1]=prefix[j]+(W+j-1)//j
    cap=0
    for i in range(lo,C):
        total=0
        for j in range(lo,C):
            if i+j+2<C or i+j>N-C:continue
            l=max(lo,C-i-1,C-j-1,N-C-i-j-2)
            h=min(C,N-lo-i-j,N-C-i,N-C-j)
            if h>l:total+=(prefix[h]-prefix[l]+j-1)//j
        if total>cap:cap=total

    return F(31*cap,40*W)
from ellptransfer_check import log_bounds,verify
if __name__=='__main__':
    C=F('.3749')
    K=F('.3751')
    D=F(5,8)
    rho=F(31,40)
    assert 1-K<D and 1-C>D and K>C
    assert (3*K-1)/2>F(1,16)
    verify(C,D,F('.14165'))
    up=lambda x:log_bounds(x)[1]
    log2=up(F(2))
    log3=log2+up(F(3,2))
    log5=log2+up(F(5,2))
    assert rho*up(F(3,2))<F(3,4) and rho*log3<1 and rho*log5<F(5,4)
    assert rho*log5*log2<F('1.2')
    assert rho*(log2+up(F(11,6)))*log3<F('1.2')
    assert 2*(1-C)+2*up(C/(1-2*C))<F('2.07')
    g,v=gain4(),small()
    print('Quartic gain lower, small-semi upper',float(g),float(v))
    assert g>F('.40516')
    assert v<F('.718')
    assert F('2.07')+v<F('3.2')
    assert F('2.14165')+g>F('2.5468')
