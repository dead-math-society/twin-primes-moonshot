"""Integer interval checks for the two- and three-factor test. Python 3."""
from functools import lru_cache

D = 12600
T = 10**11


def up(a, b):
    return -((-a) // b)


@lru_cache(None)
def log_lower(a, b):
    """A lower bound for T log(a/b) by the first 24 atanh terms."""
    assert b <= a and 2*a <= 7*b
    h, k = a-b, a+b
    return sum(2*T*h**j // (j*k**j) for j in range(1, 48, 2))


def log_upper(a, b):
    # Beyond exponent 47, the tail in scaled units is at most one.
    assert 2*T*5**49*81 <= 49*9**49*56
    return log_lower(a, b)+25


# A right sum for J(s) with upper endpoint s-1.
J = [0]*(4*D+1)
for j in range(2*D+1, 7*D//2+1):
    J[j] = J[j-1] + up(log_upper(j-D, D), j)

# Left sums over the two level ranges.
penalty = 0
for i in range(D//9, D//3):
    theta = 4*D//7 if i < 2*D//7 else D//2
    s = 9*(theta-i)
    penalty += up(2*(D-3*i)*(T+J[s-D]), i*(theta-i))
bound = 4*log_lower(7, 2) - penalty
assert 100*bound > 261*T

two = 3*log_upper(4, 3)+log_upper(2, 1)
three = 0
for i in range(D//9, D//3):
    j = i+1
    mi = max(i, D//3-i)
    mj = max(j, D//3-j)
    three += up((3*j-D)*log_lower(D//3, max(mi, mj)), j*(D-j))
    three += up(2*D*log_upper(D-i-mi, 2*D//3-j), i*(D-i))
    three += up(3*log_upper(2*D-3*i, D), D-j)
assert 1000*two < 1557*T and 1000*three < 523*T
assert 4*bound > 5*(two+three)
assert bound > two+2*three
print("Scale", T)
print("Lower bound", bound)
print("Upper bounds for model terms", two, three)

# Upper bound via a second-degree polynomial in the prime divisors.
upper_sifted = 4*(T+J[7*D//2])
first = 0
m, a, b = 4*D//7, D//9, 19*D//100
for j in range(a+1, b+1):
    first += 2*(D-3*j)*log_lower(9*(m-j)-D, D) // (j*(m-j))
# Jensen's inequality. Both positive factors increase with the logarithm.
u = log_upper(b, a)
P, Q = D*u-4*(b-a)*T, 2*D*u
assert 0 < 3*Q < 75*P
second = up(u*u*(75*P-3*Q), 50*T*P)
upper = upper_sifted-first+second
print("Upper bound", upper, "using", upper_sifted, first, second)
assert 100*upper < 398*T

# Outward-rounded claims made in the paper.
assert 10**7 * bound >= 26173845*T
assert 10**7 * upper <= 39719070*T
assert 10**6 * two <= 1556194*T
assert 10**6 * three <= 522705*T
