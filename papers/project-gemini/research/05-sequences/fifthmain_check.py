"""Exact arithmetic checks for fifthmain.tex and fifthswitch.tex.

Run with python3 fifthmain_check.py. Integral estimates imported from the
companion papers are inputs. All comparisons below use rational numbers.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O so the comparisons are checked.")


def check(label, value, target):
    """Print an upper bound rounded outward at 10 decimal places."""
    assert isinstance(value, Q)
    assert value < Q(target), (label, value, target)
    n = -((-value.numerator * 10**10) // value.denominator)
    print(f"{label:35s} <= {n // 10**10}.{n % 10**10:010d} < {target}")


def exp_bounds(t, n=40):
    t = Q(t)
    assert 0 <= t < n + 2
    lower = sum(t**k / factorial(k) for k in range(n+1))
    tail = t**(n+1) / factorial(n+1) / (1 - t/(n+2))
    return lower, lower + tail


def atan_inv(d, terms):
    return sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(terms))


# Machin's formula and the alternating series. Euler's constant is
# greater than H_n - log(n) - 1/(2n) by the trapezoid rule for 1/x.
pi_lo, pi_hi = Q('3.14159'), Q(22, 7)
assert pi_lo < 16*atan_inv(5, 8) - 4*atan_inv(239, 5)
assert pi_hi > 16*atan_inv(5, 9) - 4*atan_inv(239, 4)
rt2, rtpi = Q('1.41422'), Q('1.773')
assert rt2**2 > 2 and rtpi**2 > pi_hi
assert Q(9, 16)*pi_lo > Q(7, 12)  # Gamma(5/2)^2
gamma_lo = Q('.57721')
log1000_hi = Q('6.9077553')
assert exp_bounds(log1000_hi, 50)[0] > 1000
assert sum(Q(1, i) for i in range(1, 1001)) - log1000_hi - Q(1, 2000) > gamma_lo
e_lo, e_hi = exp_bounds(1)
assert 2/e_lo < Q(4, 5)
assert exp_bounds(Q(3, 2)/(e_lo-1))[1] < 1 + 4/e_hi

# Lemmas 1 and 2. Each variable term decreases for m,j >= 24.
m = j = 24
rho = Q(3, 5)
a_small = Q(3, 2)**m / (factorial(m-1)*(m-Q(3, 2)))
a_large = (1 + 4*rho**m) / exp_bounds(Q(3, 2)*gamma_lo)[0]
check("A terminal bound", a_small+a_large, '.421')
check("B unweighted bound",
      Q(1, 10**4)+Q('1.000001')*rt2*Q('4.049')/pi_lo, '1.823')
z_small = Q('6.4')*2*rt2/pi_lo * (1+Q(5, 4*(j-3)))**3
z_large = 4*(e_hi**2/2 + 3*rtpi/4 * 4**(j-1)*Q(5, 4)**j/factorial(j-1))
check("T,U at z <= 1, scaled", z_small, '6.9')
check("T,U at z > 1, scaled", z_large, '15')
assert Q('6.9') + 15 < 24
check("B iteration error", 24*(Q(4, 3)*rho + 2 + 1)*rho**24/(1-rho), '.0012')

# The two averaged expectations are inputs from fifthtail and fifthunion.
b_mean, a_mean = Q('.38564'), Q('.36075')-Q('.03210')
sq = Q(7, 3)/pi_lo * Q('.421') * a_mean * (Q('1.823')*b_mean + Q('.0012'))
coef = Q('.26902')
assert sq < coef**2
print("Averaged coefficient                < 0.26902")

# Sieve coefficient on 0 <= s <= 1/62 and the K_r estimate.
assert 2/Q(5, 8) == Q(16, 5)
assert 2/(Q(5, 8)-Q(1, 62))**2 < 6
assert (1+Q(7, 2)/(60-4))**4 < 3

# Geometric sums. Section 7 of absolute gives |J_r| <= 2*pi^(r-2)/r!.
q, h = Q(8, 9), Q(8, 21)
model = Q(1, 10**20)
assert 4*pi_hi**60/factorial(62)/(1-pi_hi/63) < model
main = Q(8, 5)*coef/(1-q)
switch = Q(8, 5)*Q('.6015')/(1-q)
extra = 12/(1-h)
fallback = Q('4.84236')
assert main == Q('3.873888') and switch == Q('8.6616')
assert extra == Q(252, 13)
assert 2*coef/(1-q) == fallback
check("K=100 switched sieve alone", switch*q**50 + extra*h**50 + model, '.023987')
check("K=100 original sieve", fallback*q**50 + model, '.01342')
check("K=100 combined", main*q**50 + extra*h**50 + model, '.01073')
assert 2 - Q('1.989') - Q('.01073') == Q('.00027')
assert 2 - Q('.022') + Q('.01073') < Q('1.989')

# Semiprime corollary. After clearing denominators the two partial
# fraction identities are quadratic, so three rational test points suffice.
a, b, c = Q(1, 3), Q(3, 8), Q(1, 2)
assert 1-b == (2+3*b)/5
for u in (a, b, c):
    num = 2*(2*u-Q(2, 3))
    assert 5*num == (-Q(10, 3)*(1-u)*(2+3*u) + Q(8, 3)*u*(2+3*u)
                     + 18*u*(1-u))
    assert num == -Q(4, 3)*(1-u)**2 - Q(4, 3)*u*(1-u) + Q(8, 3)*u
logs = [(6, (2+3*b)/(2+3*a)), (Q(8, 3), (1-a)/(1-b)),
        (-Q(10, 3), b/a), (Q(4, 3), (1-c)*b/((1-b)*c))]
assert [v for _, v in logs] == [Q(25, 24), Q(16, 15), Q(9, 8), Q(3, 5)]
approx = Q(8, 3)*(1/(1-c)-1/(1-b))
assert approx == Q(16, 15)
assert sum(abs(w) for w, _ in logs) <= 14
for w, v in logs:
    t = (v-1)/(v+1)
    assert abs(t) <= Q(1, 4)
    approx += 2*w*sum(t**(2*i+1)/(2*i+1) for i in range(6))
err = 14*2*Q(1, 4)**13/(13*(1-Q(1, 16)))
assert Q('.40999040') < approx < Q('.40999042')
assert err < Q('.00000004')
check("Semiprime integral", approx+err, '.409991')
check("Semiprime total",
      Q('3.6171552619204') - Q('.4530640981214') + Q('.409991'), '3.5741')

# Page 3 of the guide, applying Appendix C at Y=2.
from math import isqrt
c2_low=Q(4999,5000)
for k in range(3,5002):
    if all(k%j for j in range(2,isqrt(k)+1)):
        c2_low*=1-Q(1,(k-1)**2)
assert c2_low>Q('.66')
assert 1-Q('20.65')/(32*Q('.66'))>Q('.022')
assert 1-Q('1.956')/2==Q('.022')
print('Signed progression criteria checked.')
