"""Rational interval checks for ninthparity.tex. Python 3, no dependencies."""
from fractions import Fraction as F

SCALE = 10**16

def ceil_ratio(a, b):
    return (a + b - 1) // b

def logs(x):
    """Enclose log x by the positive atanh series."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    lo = 2*sum(z**j/j for j in range(1, 61, 2))
    return lo, lo + 2*z**61/(61*(1-z*z))

def first_cost(K=20000):
    # v=(5K+2i)/(37K), y=2(K-i)/(5K). Left rectangles.
    cost = 0
    for i in range(K):
        r, s = 2*(K-i), 5*K
        cost += ceil_ratio(148*K*SCALE*(36*s**3+9*s*r**2-4*r**3),
                           (5*K+2*i)*(17*K-2*i)*36*s**3)
    return F(cost, SCALE)

def rough_start():
    return (F(37, 11)*(logs(F(17, 5))[0] + F(1,6)*F(5,17)*F(2,5)**3/3)
            - first_cost() - 4*logs(F(10, 7))[1])

def triple(M, cutoffs):
    """Sum upper rectangles for C, accumulating from the right."""
    assert all((a*M).denominator == 1 for a in cutoffs)
    C = {}
    total = 0
    for i in range(M//3, int(M*min(cutoffs))-1, -1):
        for j in range(i, (M-i)//2+1):
            # v, u, w all positive. h <= 5*M*max(psi(u),psi(w)).
            h = max(min(5*(M-j-1), 2*M+3*j),
                    min(5*(i+j), 2*M+3*(M-i-j-2)))
            total += ceil_ratio(10*M*M*SCALE, i*j*(M-i-j-2)*h)
        if F(i, M) in cutoffs:
            C[F(i, M)] = F(total, SCALE)
    return C

def main():
    bounds = {F(1,4): ("1.1214", ".4935"), F(13,50): (".9049", ".3762"),
              F(267,1000): (".7492", ".3045"), F(2,7): (".3104", ".1529")}
    C = triple(21000, bounds)
    A0 = rough_start()
    for a, (lo, hi) in bounds.items():
        A = A0 - 2*logs(3*a/(2-5*a))[1]
        print(f"a={a}, R>={float(A):.8f}, C<={float(C[a]):.8f}")
        assert A > F(lo) and C[a] < F(hi)
    assert F(".3104") - F(".1529") - F("17.15")*(F(".294")-F(2,7)) > F(".015")
    assert F(".3104") - 2*F(".1529") == F(".0046")
    assert F(".9049") - 2*F(".3762") == F(".1525")
    assert (1-F(".15"))*F(".7492") - 2*F(".3045") == 2*F(".01391")

    assert F("2.00259588") - F(".01391") < F("1.98869")

if __name__ == "__main__":
    main()
