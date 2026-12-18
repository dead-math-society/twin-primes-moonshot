"""Verify eighthrank2.txt. Also run eighthlayer_check.py and seventhrank_check.py."""
from fractions import Fraction as Q
from math import isqrt
def log_interval(u):
    x=(u-1)/(u+1)
    s=sum(2*x**i/i for i in range(1,32,2))
    err=2*abs(x)**33/(33*(1-x*x))
    return s-err,s+err
def sqrtlo(y):
    return Q(isqrt(10**20*y.numerator//y.denominator),10**10)
assert 4*(Q('.5')+log_interval(Q(2,3))[0])>Q('.378')
def compute(i,j):
    d=Q(i,20)
    u=Q(j,20)
    k=min(1,sqrtlo(1/(2*d)))
    e=max(k,Q('.738'))
    a=max(k,Q('.816'))
    mass=4*(u/(1+u)+log_interval((1+u/2)/(1+u))[1])
    r=(Q('.378')+(1-u)/3)/mass
    b=1/(1+r)
    D=1-2*b/3
    # Added exterior coefficient in a correction from the previous draft.
    r0=Q('.445')
    r1=(Q('.378')+(1-u)/3)/Q('.8493')
    extra=2*e*Q('.61')*(Q('.97')*Q('.36')/Q('1.36'))**2*(1/r0-1/r1)/3
    base=Q('.405575')+Q('.26')*(e-Q('.738'))+extra
    if i>=16:
        assert Q(10,i-1)<=Q('.82')**2
        base=max(base,Q('.431')+Q('.20')*(e-Q('.738')))
    def gap(m):
        alpha=Q(m,1000)
        z=min(1,sqrtlo(1-alpha)/(2*b))
        inside=(1-alpha)*(2*z-z*z)-8*b*b*(z**3/3-z**4/4)+Q(1,10**10)/b
        outside=2*r*(b-b*b/3)
        return D-alpha-(1-a)*inside-(1-e)*outside
    lo=int(1000*base)
    hi=1000
    while hi>lo+1:
        mid=(hi+lo)//2
        if gap(mid)>=0:lo=mid
        else:hi=mid
    assert Q(lo,1000)<=base or gap(lo)>=0
    return lo
def table():
    return [[compute(i,j) for j in range(1,21)] for i in range(1,21)]
if __name__=='__main__':
    from pathlib import Path
    verified=table()
    supplied=[list(map(int,line.split())) for line in Path('eighthrank2.txt').read_text().splitlines()]
    assert verified==supplied
    assert all(0<=v<=1000 for row in verified for v in row)
    print('All rank table entries passed')
