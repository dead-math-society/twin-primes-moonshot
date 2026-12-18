"""Rational certificates for ninthdirect.tex. Run with Python 3."""
from fractions import Fraction as Q
from math import factorial, isqrt


def log_bounds(x):
    """Outward bounds from log x = 2 atanh((x-1)/(x+1))."""
    z = (x - 1) / (x + 1)
    assert abs(z) < 1
    n = 100
    val = 2 * sum(z ** (2*j+1) / (2*j+1) for j in range(n))
    err = 2 * abs(z) ** (2*n+1) / (1-z*z)
    return val-err, val+err


def semiprime():
    a, total = Q('.454'), 0
    for u, w in ((Q(1, 10), Q(1, 2)), (Q(1, 3), Q(1))):
        # Enclose the positive-part breakpoint.
        scale = 10**14
        v = (1-Q(isqrt(int((1-2*a*w) * scale**2)), scale)) / 2
        lo = v - Q(1, scale)
        assert u < lo < v < (Q(1,3) if w < 1 else Q(1,2))
        assert 2*lo*(1-lo) < a*w <= 2*v*(1-v)
        log_upper = log_bounds(v*(1-u)/((1-v)*u))[1]
        total += 4*(a*w*log_upper - 2*(lo-u))
    assert total < Q('.030279')
    assert a*Q('.905598') - Q('.030279') > Q('.380862')
    print('Semiprime loss below', float(total) + 1e-14)


def exp_negative(x):
    """Approximation to exp(-x) with absolute error < 10^-65."""
    assert 0 <= x <= 80
    base = x/128
    s = sum(base**k / factorial(k) for k in range(61))
    # Taylor remainder < 2/61! and t -> t^-128 is 128-Lipschitz on t >= 1.
    assert Q(256, factorial(61)) < Q(1, 10**68)
    scale = 10**68
    return Q(int(scale/s**128), scale)


def certificate(v, D, weights, target):
    """Prove c < target by combining the first three residue equations."""
    # pi interval from the alternating series in Machin's identity.
    pi = Q('3.141592653589793')
    atan = lambda n: sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(20))
    machin = 16*atan(5)-4*atan(239)
    assert pi < machin-Q(20,5**41) < machin+Q(20,5**41) < pi+Q(1,10**15)
    assert 3 < v < 5 and 3 < D <= 4 and sum(map(abs,weights)) < 1
    assert weights[1] < 0 and weights[2] < 0
    assert weights[0] > abs(weights[1])/25 + abs(weights[2])/625
    u = pi**2
    series = [1, u/6-v, 7*u**2/360-v*u/6+v**2/2,
              31*u**3/15120-7*v*u**2/360+v**2*u/12-v**3/6]
    f = lambda j: sum(w/Q(j)**(2*d) for d,w in enumerate(weights, 1))
    nodes = [(v*j*j, 2*(-1)**(j+1)*f(j), exp_negative(v*j*j)) for j in range(1,5)]
    coeff = []
    for k in range(251):
        r = sum(w*series[d-k]*v**k/factorial(k)
                for d,w in enumerate(weights,1) if d >= k)
        r -= sum(weight*e*y**k/factorial(k) for y,weight,e in nodes)
        coeff.append(r)
    # Large Poisson indices and rounding cost < 10^-8 in the identity,
    # including the replacement of pi in the local coefficients.
    assert 64*Q(80**251,factorial(251)) < Q(1,10**9)
    # Odd j >= 5 are the only positive terms among the remaining nodes.
    # Bound their tail past 401 by an integral starting at 401.
    rest = 2*D*(sum(f(j) for j in range(5,402,2))+weights[0]/802)
    rhs = D*sum(max(0,-r) for r in coeff[2:]) + rest + Q(1,10**8)
    assert coeff[1] > coeff[0]
    bound = (rhs - 2*coeff[0])/(coeff[1]-coeff[0])
    print('v =', v, 'upper bound on c', float(bound))
    assert bound < target


if __name__ == '__main__':
    semiprime()
    E = Q('.00259588')
    D = Q(16,5) + Q(6,77**2)
    assert Q('1.57')**2*D/8 < Q('.9863')
    assert (Q('.380862') - Q('.60')**2)/Q('1.454') > Q('.0143')
    assert 2+E-Q('.0143') < Q('1.9883')
    def cosh_minus_one_upper(s):
        assert 0 < s < 1
        return sum(s**(2*k)/factorial(2*k) for k in range(1,9)) + Q(2,factorial(18))
    assert D < Q('3.2011') and cosh_minus_one_upper(Q('.6')) < Q('.185466')
    assert Q('2.58') + Q('3.2011')*Q('.185466') < Q('1.984')*Q('1.6')
    s = Q('.095')
    assert cosh_minus_one_upper(s) < Q('.004517')
    assert s*Q('.380862')-4*Q('.004517') > Q('.0173')*(1+s*Q('.454'))
    for v, cap, w, target in (
        ('4.75', 4, (9563827,-2667651,-892584), '1.979'),
        ('3.30', D, (15189945,-9047884,-5495487), '1.983'),
    ):
        certificate(Q(v), cap, [Q(a,10**8) for a in w], Q(target))
