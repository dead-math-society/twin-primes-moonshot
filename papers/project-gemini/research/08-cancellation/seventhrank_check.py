"""Exact rational certificate for seventhrank.tex. Run with Python 3.8+."""
from fractions import Fraction as F
from itertools import accumulate
from math import floor, isqrt
r,R,lam,alpha=F('0.445'),F('0.36'),F('0.97'),F('0.405')
D=1-2/(3*(1+R))
V=D+(2*R**2/r-2*R)/(3*(1+R)**2)
A=lam*R/(r*(1+R))

def logarithm_bounds(x):
    z=(x-1)/(x+1)
    low=2*sum(z**k/k for k in range(1,16,2))
    return low,low+2*z**17/(17*(1-z*z))

def certify(M):
    assert M%25==0
    shift=18*M//25
    den=(3400*M)**2
    assert (1-alpha)*den==119*den//200
    assert (1-lam)*3400==102 and lam/(1+R)*3400==2425
    g=[119*den//200-(102*M+2425*i)**2 for i in range(3*M+10)]
    plus=list(accumulate([max(0,t) for t in g],initial=0))
    minus=list(accumulate([max(0,-t) for t in g],initial=0))
    assert minus[1]==0 and 0<A<1
    Dc=(2*M*den)*(20*M)*3000
    for e in [738,1000]:
        eta=F(e,1000)
        B0=floor(F('.78')*r*eta*A**2*Dc/M**2)
        worst=F(1)
        for j in range(M):
            m=F(j,M)
            h_num=16*M-13*j  # h = h_num/(20M)
            theta_num=min(5*M,11*j)  # theta = theta_num/(5M)
            value=0
            for s in [-1,1]:
                # Maximal and minimal lengths in grid cells, for both signs.
                hi=M+s*j+(s==1)
                lo=hi-1
                opphi=2*M-lo
                opplo=opphi-1
                for i in range(hi):
                    # Both sums use MINIMUM distance in grid units, namely
                    # max(0,abs(i-i')-1) for same signs and i+i'+shift otherwise.
                    p=plus[1]+plus[i]+plus[hi-1-i]+plus[i+shift+opphi]-plus[i+shift]
                    n=minus[i]+minus[max(lo-i-1,0)]
                    # i<=lo. The diagonal cell contributes zero to n.
                    n=5*M*n+(5*M+s*theta_num)*(minus[i+shift+opplo]-minus[i+shift])
                    # P <= p/(2*M*den), N >= n/(5*M*2*M*den).
                    # Scale by Dc, round the quadratic penalty down and maximum up.
                    C=1104*h_num*p-4*(1000-e)*n
                    B=B0*max(0,M-i-1,i-M)**2
                    if C<=0: H=0
                    elif C>=2*B: H=C-B
                    else: H=(C*C+4*B-1)//(4*B)
                    value+=H+552*(20*M-h_num)*p
            gap=2*lam*D-lam*lam*V-alpha-2*r*(1-eta)*(A-A*A/3-A*m*m/2+A*A*m**3/6)-F(value,2*M*Dc)
            if gap<worst:
                worst=gap
                loc=m
        threshold=F('.000575' if e==738 else '.069322')
        assert worst>threshold
        print('M =',M,'eta =',eta,'gap >',threshold,'minimizing j =',loc*M)
        
assert 2-4*logarithm_bounds(F(4,3))[0]<F('.8493')
low,high=logarithm_bounds(F(3,2))
assert F('.378')<2-4*high<=2-4*low<F('.3782')
assert F('.8493')*r<F('.378') and F('.8493')*F('.39')<F(1,3)
assert (1-F('.184'))**2<F(2,3) and F('.7071')**2<F(1,2)
lower=F(7071,10000)
for i in range(8):
    y=1+F(2*i+1,16)
    v=1/(1+y/2)
    qinv=F(isqrt(10**16*v.numerator//v.denominator),10**8)
    lower+=2*v/(1+y)**2*(qinv-F(7071,10000))/(8*F('.3782'))
assert lower>F('.73835')
print('Exterior reciprocal mean > 0.73835')
certify(400)

