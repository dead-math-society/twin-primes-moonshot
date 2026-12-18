"""Rational constant checks for ninthshift.tex. Run without Python -O."""
from fractions import Fraction as Q

e = Q(1,10**6)
# For 0<t<=e, 2*((1-t)^(-2)-1)<= (4/(1-e)^2)*t.
k = 4/(1-e)**2
# e^z <= 1/(1-z), z in [0,1).
assert k/(1-k*e) < 5
assert Q(200)/Q('.39') < 600
assert 1-Q(6,10)>Q('.39')
assert Q('.9')**(-8) < 3
assert 3*600*5 < 10**4
b = Q('.0136')
assert 1-Q(1,2)/Q('.5069')>b
assert Q(9,4)-Q(3,4)/Q('.338')>2*b
assert Q('2.00259588')+Q(1,10**6)-b == Q('1.98899688')
assert Q('1.98899688') < Q('1.989')
assert Q('.5')-Q('.4864')==b
assert Q('.25')-Q(1,10**6)==Q('.249999')
print("ninthshift: all constant checks passed")
