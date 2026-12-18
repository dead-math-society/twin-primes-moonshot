"""Rational verification of numerical implications in sixthscale.tex."""
from fractions import Fraction as Q
from math import factorial


def middle_prime_integral():
    # Composite midpoint rule. Both branches of theta end on the grid.
    H = 12000
    assert H % 8 == 0 and H % 3 == 0 and H % 20 == 0
    assert 9 * (415 + 2 * 26 * 7 + 2 * (49 + 17)) < 8200
    total = 0
    for j in range(H // 3, 9 * H // 20):
        u = Q(2*j + 1, 2*H)
        r = 10 * (1-2*u) * (Q(9, 10)-u) / u
        z = (r-1) / (r+1)
        assert 0 <= z <= Q(7, 10)
        upper_log = (2 * sum(z**k / k for k in range(1, 44, 2))
                     + 2 * z**45 / (45 * (1-z*z)))
        theta = min(1-u, (2+3*u)/5)
        height = upper_log / (u*(1-u)*theta)
        total += -(-height * 10**12 // H)
    assert total == 810701150903
    error = (Q(9, 20) - Q(1, 3)) * 8200 / (24*H**2)
    assert Q(total, 10**12) + error < Q('.810702')
    return Q('1.7163') - Q('.810702')


def d(k):
    return Q(1, factorial(k)*factorial(k-1))


def verify():
    chen = middle_prime_integral()
    assert chen == Q('.905598')
    # e^(-10) < 1/22000 by the elementary positive Taylor series.
    assert sum(Q(10**k, factorial(k)) for k in range(25)) > 22000
    e = Q(1, 22000)
    b = Q(1, 100)
    q = 2*b
    H = [factorial(j)*sum(d(k)*d(j+2-k) for k in range(1, j+2))
         for j in range(1, 5)]
    assert H == [1, Q(5, 6), Q(7, 12), Q(7, 20)]
    tail = 90*q**5*(5-4*q)/(1-q)**2
    assert 1-e**8-sum((90*j-1)*b**j*h for j,h in enumerate(H, 1))-tail > Q('.0949')
    assert Q('.3204')*chen*(1-81*e**8) > Q('.290153')
    assert Q('.290153')/Q('1.3204') > Q('.21974')
    assert (Q('.290153')-Q('.2051'))/Q('1.3204') > Q('.0644')
    b = Q(1, 10**12)
    C = Q('.9')/b
    assert Q('.36')*(Q('.9')-b)*chen*(1-11*e) > Q('.293267')
    assert 2*C*(b/2+b*b/(1-b)) < Q('.90001')
    assert 15000*3*C*(10*b)**4/(b*b) == Q('.000405')
    assert 1-e-Q('.90001')-Q('.000405') > Q('.0995')
    assert (Q('.293267')-Q('.2005'))/Q('1.324') > Q('.070')
    assert Q('.293267')/Q('1.324') > Q('.2215')
    for lower, upper in [('.21974', '1.791'), ('.0644', '1.9464'),
                         ('.070', '1.941'), ('.2215', '1.7893')]:
        assert Q('2.01073')-Q(lower) < Q(upper)
    print('All scale-correlation numerical implications passed.')


if __name__ == '__main__':
    verify()
