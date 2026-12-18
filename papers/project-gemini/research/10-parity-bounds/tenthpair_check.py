"""Upper estimates for the two-sided weights in tenthpair.tex."""
from fractions import Fraction as F

def logarithm(n,d,upper=True):
    z=F(n-d,n+d)
    assert 0<=z<1
    value=2*sum(z**j/j for j in range(1,31,2))
    if upper:
        value+=2*z**31/(31*(1-z*z))
    return value

bound=(F(10,3)*logarithm(3,2)+5*logarithm(9,8)+2*logarithm(16,15)
       -3*logarithm(25,24,False)+2*logarithm(5,3)+F(4,5))
print("semiprime row",float(bound))
U,V,L=map(F,('3.76874','.48136','1.14074'))
assert bound<U
assert 2*L==F('2.28148') and U+V-L==F('3.10936')
assert 2*(L-V)==F('1.31876') and U+3*V-L==F('4.07208')
for a,c in [('.16','.089'),('.30','.0068'),('.361','.3939'),('.2684','0')]:
    t=F(a)
    tilt=a in ('.361','.2684')
    gain=(2*L*t-(U+V-L)*t*t if tilt else 2*(L-V)*t-(U+3*V-L)*t*t)
    result=(gain-F(c))/(1+t)**2
    print("conditional T/N at",a,float(result))
    assert result>F('.24138' if a=='.2684' else '.01318')
