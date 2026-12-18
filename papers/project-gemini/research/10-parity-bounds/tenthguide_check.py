"""Combine the estimates from the companion papers. No native dependencies."""
from fractions import Fraction as F
from tenthanalytic_check import logpos, switch
from tenthshifts_check import c, b
from tenthswitch_check import R,idx

def high(x):
    return logpos(x)+F(1,10**10)

l,u,z=map(F,('.265','.267','.2'))
V=F(7,10)*switch(z,l,10000,True)
P=(4*u-1)**3/(144*z**4)
def mean(a):
    return b(a)-1-c(a)
def positive(a):
    hi,lo=high(a/z),logpos(a/z)
    return hi**2/(2*(1-2*z))+((a-z)*hi-z*lo**2)/((1-2*z)*(1-2*u))
L=[l+(u-l)*i/32 for i in range(33)]
cost=max(mean(a)+positive(d) for a,d in zip(L,L[1:]))+V+P
print("uniform phase cost",float(cost))
assert V<F('.00893')
assert cost<F('.00783')
assert (F('.1705')-F('.008')-F('.136'))/2 == F('.01325')
assert R(idx('.267'))>F('.76859')
assert F('.1855')*F('.76859')>F('.1345')+F('.008')
a=F('.2675')
s=F('.1877')
assert (1+s)*F('.62')<1-s
d=(1+s)*(1+c(a))-(1-s)*b(a)
print('minor arc threshold',float(d))
assert d>F('.47669')
assert F('.02636')+F('.47669')==F('.50305')
assert 2+F('.00190886')-F('.02636')/2==F('1.98872886')

# The isolated cutoff uses the same enlarged upper endpoint .267
# in the volume bound V. Here H and the four-mark term use .260.
a=u=F('.260')
value=mean(a)+positive(a)+(4*a-1)**3/(144*z**4)+F(7,10)*switch(z,a,10000,True)
print('fixed phase cost',float(value))
assert value<F('.01081')
assert F('.18777')-F('.01081')-F('.1506')==F('.02636')
