"""Rational checks for seventhscale.tex. Use Python 3 without -O."""
from fractions import Fraction as F


def upper_log(q):
    t = (q-1)/(q+1)
    assert 0 <= t <= F(1, 2)
    return 2*sum(t**j/j for j in range(1, 33, 2)) + 2*t**33/(33*(1-t*t))


def verify():
    eta = F(1, 10**6)
    M, V, I, W = map(F, ('1.4452','1.07','.438','4.813'))
    l2 = upper_log(F(2))
    l45 = l2 + upper_log(F(9, 4))
    assert l45/2+l2+6*eta < M
    assert l45/4+l2+6*eta < V
    assert upper_log(F(27, 20))/2+upper_log(F(4, 3))+24*eta < I
    # Bound the second derivative in the integral of Section 3.
    assert F(1, 2)+F(2, 4)+2*upper_log(F(3))/8 < F('1.3')
    h = F(2, 100)
    J = h*sum(upper_log(1+h*F(2*j+1, 2))/(2+h*F(2*j+1, 2))
              for j in range(100)) + 2*F('1.3')*h**2/24
    assert 4*(1+J) < F('5.626')
    assert (4*(1+J)+4)/2 < W
    chen = F('.905598')  # Input proved in sixthscale.tex
    for row in [('.012','.53','1.024144','.020863','.00219','.02037'),
                ('.13','1','1.2769','.133207','.03406','.10432')]:
        b,c,coef,loss,lower,target = map(F, row)
        assert (1+b)**2 == coef
        assert (2*b+b*b)*chen - b*b*M*W > loss
        assert F(1,2) > b*I and 1 > b*M
        assert (1-b*M)**2-(1+V*b*b-2*(F(1,2)-b*I)**2)/c > lower
        assert loss/coef > target
        assert F('2.0083167')-target < F('1.989')
    assert (loss+lower-F('.14'))/coef > F('.02135')
    assert F('2.0083167')-F('.02135') < F('1.989')
    assert F('2.0083167')-target < F('1.903997')
    assert (loss-F('.10854'))/coef > F('.0193178') > F('2.0083167')-F('1.989')
    b,c=F('.01135'),F('.5272')
    assert (1-b*M)**2-(1+V*b*b-2*(F(1,2)-b*I)**2)/c > F('.000029')
    assert (2*b+b*b)*chen-b*b*M*W > F('.0197776')
    assert F('.0197776')/(1+b)**2 > F('.019336') > F('.0193167')
    print('All logarithmic-shift checks passed.')


if __name__ == '__main__':
    verify()
