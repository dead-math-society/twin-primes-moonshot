"""Exact probability of missing all admissible sets of small factors."""
from fractions import Fraction
from math import comb

def missing(j):
    # Partition failures by the largest index of violation.
    t = [Fraction(max(k-7, 0), 2*k+3) for k in range(j+1)]
    g = [Fraction(1) for k in range(j+1)]
    for k in reversed(range(j)):
        g[k] -= sum(comb(j-k,r-k)*t[r]**(r-k)*g[r] for r in range(k+1,j+1))
        assert 0 <= g[k] <= 1
    return g[0]

if __name__ == '__main__':
    bounds = {
        25: ("0.00124","3.99627"),
        48: ("0.25708","3.22876"),
        64: ("0.72767","1.81697"),
        80: ("0.95560","1.13320"),
        100: ("0.99825","1.00524"),
        120: ("0.9999709","1.0000872"),
    }
    assert 1-missing(8) == Fraction(1,19**8)
    for k, (lo, hi) in bounds.items():
        err=missing(k-1)
        assert Fraction(lo) <= 1-err <= 1+3*err <= Fraction(hi)
        print(k, float(err),float(1-err),float(1+3*err),flush=True)
