"""Exact arithmetic for the triple correction. Keep assertions enabled."""
from fractions import Fraction as Q
# a_*, d, h, group capacities, saving in units of 1e-5
rows = [
(4200,40,90,3600,2259,66),
(4300,48,100,3594,2211,90),
(4400,44,101,3579,2235,92),
(4400,59,123,3558,2145,135),
(4500,65,138,3531,2109,170),
(4600,70,148,3516,2079,200),
(4700,78,165,3489,2031,247),
(4800,83,197,3408,2001,303),
(4900,83,200,3399,2001,317),
(5000,83,201,3396,2001,329),
(7000,83,220,3339,2001,423),
(9000,83,220,3339,2001,447)]
theta=Q(62499,100000)
def forward(theta,d,h):
    z=theta/3-d
    assert z>Q(1,5) and z+h<Q(1,4)
    assert 0<h<3*d and 3<theta/z<4
    x=3*d/z
    excess=(x*x/2-x**3/3+5*x**4/24)/theta
    low=Q(0)
    for j in range(100):
        a,b=j*h/100,(j+1)*h/100
        assert z+b<theta/2
        def M(y):return y*y/(2*z)-y**3/(6*z*z)
        low+=(M(3*d-a)-M(3*d-b))/((z+b)*(theta-z-b))
    return low-excess
def reverse(theta,d,h,a,H,J):
    z=theta/3-d
    assert 0<1-3*z<2*z and 1-3*(z+h)>z+h
    assert H<=1-3*(z+h)
    assert J<=min(1-2*(1-3*z),6*z/5)
    assert a+H+J>1
    cost=Q(0)
    def vol(v):return sum(c*max(0,v-j*h)**3 for j,c in enumerate([1,-3,3,-1]))/6
    for j in range(300):
        p,b=j*h/100,(j+1)*h/100
        t0=1-3*z-b
        t1=1-3*z-p
        level=min(1-t1,(2+3*t0)/5)
        assert a+level>1
        cost+=(vol(b)-vol(p))*a/(6*z*z*(z+p)*t0*(a+level-1))
    return cost
for *row,save in rows:
    a,d,h,H,J=(Q(v,10000) for v in row)
    gain=forward(theta,d,h)-reverse(theta,d,h,a,H,J)-(2/theta-Q(16,5))
    print(row, float(gain))
    assert gain>Q(save,100000)
