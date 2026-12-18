"""Rational checks in eighthalt.tex, using the earlier Q quadrature of sixthmain_check.py."""
from fractions import Fraction as Q
from math import factorial
pi=Q("3.14159")

def expbounds(t,n=100):
    t=Q(t)
    assert 0 <= t < n
    p=sum(t**i/factorial(i) for i in range(n+1))
    return p,p+t**(n+1)/factorial(n+1)/(1-t/(n+2))

def logbounds(t):
    t=Q(t)
    y=(t-1)/(t+1)
    assert 0 <= y <= Q(1,2)
    p=sum(2*y**i/i for i in range(1,42,2))
    return p,p+2*y**43/43/(1-y*y)

# Euler's constant from harmonic sums at 1024.
h=sum(Q(1,i) for i in range(1,1025))
l,u=logbounds(2)
assert h-10*u-Q(1,2048) > Q(".57721")
assert h-10*l-Q(1,2050) < Q(".57722")
assert expbounds(".57721")[0]*Q(".562")>1+Q(".000012")
assert expbounds(".57722")[1]*Q(".56")<1-Q(".000012")
assert expbounds(".57")[0]*Q(".57")>1
assert expbounds(12)[0]>160000
assert Q(2,1)/(Q(5,8)-Q(1,76))<Q("3.3")
assert Q(2,1)/(Q(5,8)-Q(1,160000))<Q("3.201")
assert Q(".943")**2>Q(8,9)
assert Q("1.7")*Q("2.2")/(Q(8,9)*(1-Q(".943")))<200
# Maynard with s delta <= .0001.
th=(3+Q(".05")/7)/10000
eta=Q(".1")/70000
assert th<Q(1,42) and 0<eta<(1-42*th)/4
assert Q(".099")<min(Q(".1")-7*th/5-eta,Q(".5")-19*th-eta)
assert 2*(6+Q(1,9))/10000<Q(".099")
assert Q(".49")-(6+Q(1,9))/10000>Q(".48")
R=[Q(1)]*65
for n in range(65,513):
    R.append(sum(R[-64:])/n)
assert R[-1]<Q(5,10**8)
assert 2*expbounds(".57722")[1]*R[-1]/9<Q(2,10**8)
print("Dickman 8 upper bound",float(R[-1]))
assert Q("3.201")*Q(".57")-Q(".56")<Q("1.266")
assert Q("1.6")*Q(".57")-Q(".56")<Q(".36")
assert Q("1.6")*Q(".50")>Q(".562")
assert Q(".49")*Q("2.05")>1
# Norm bounds.
ein4=sum(Q(4**i,i*factorial(i)) for i in range(1,60))
ein4+=Q(4**60,60*factorial(60))/(1-Q(4,61))
assert ein4<Q("17.67") and expbounds(34-Q(".75")*Q("17.67"))[0]>10**9
assert 2*u+2*Q(".57722")+Q(2,10000)<Q("2.541")
assert expbounds((Q(22)-Q("2.541"))/2)[0]>10000
assert Q("6.4")+16*Q(22,7)<60
assert 60*(2**74+22**74)/(pi*factorial(74))<Q(".001")*Q(4,3)**75
c=Q(".001")+expbounds(Q(".75")*Q("2.541"))[1]*Q("4.01729")/(2*pi)
assert c<Q("4.31")
print("Fourier constant",float(c))
assert 3*Q("4.31")<Q("3.84")**2*Q(8,9)
# Final constants.
slope=Q("3.84")*Q("1.266")*Q(".57")**2/Q(".099")
intercept=slope+Q("3.84")/2*Q("2.05")*Q(".36")
assert slope<16 and intercept<19
assert Q("3.84")/2*Q(".57")*Q(".562")*2<Q("1.3")
assert Q("3.84")/2*Q("1.61")*Q(".57")**2<Q("1.1")
print("delta coefficient",float(slope),"times s plus",float(intercept))

assert R[192]<Q(".055")
assert R[384]<Q(".0000221")
assert R[448]<Q(".00000102")
assert 2*R[192]/Q(".48")+R[512]/Q(".49")<Q(".24")
assert Q(".36")*Q(".24")<Q(".1")
for s,eps,m,b,m2,b2 in [
    (7,Q("1.2e-5"),93,Q("7.1e-6"),59,Q("5.7e-6")),
    (8,Q("4.6e-7"),104,Q("2.1e-7"),66,Q("1.5e-7")),
    (9,Q("2e-8"),116,Q("1e-8"),74,Q("5.1e-9"))]:
    assert 2*expbounds(".57722")[1]*R[64*(s-1)]/s<eps
    for A,coef,bias in [(Q("3.84"),m,b),(Q("2.437"),m2,b2)]:
        c=A/2*(Q(".1")+Q("1.601")*Q(".57")**3/Q(".099")*(2*s+2))
        d=A/2*Q(".57")*Q(".562")*eps/2+Q("1.1e-9")*expbounds(4*(9-s))[1]
        assert c<coef and d<bias
        print('s, A, coefficient of delta, extra bound',s,float(A),float(c),float(d))

        if s==7 and A==Q('2.437'):
            assert c<Q("58.511") and d<Q(".000005622")
