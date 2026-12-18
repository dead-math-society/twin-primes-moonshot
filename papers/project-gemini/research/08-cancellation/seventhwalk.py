"""Enclose the Spitzer recurrence for E sqrt(D_n). Python 3.8+, run without -O."""
from math import isqrt

Q = 10**30
R = isqrt(Q*Q//8)  # lower bound on Q * 2^(-3/2)
assert 8*R*R <= Q*Q < 8*(R+1)**2
L = sum(2*Q//(j*3**j) for j in range(1,81,2))
assert 3*Q < 3**81  # log(2) series tail below one unit

def rounded(a,b,upper):
    return (a+b-1)//b if upper else a//b

def gamma_tail(n,second,upper):
    # Q times 2^(-3n/2) E_n(3n log(2)/2), or
    # Q times 2^(-3n/2) (3/4)^n E_n(2n log(2)).
    log2 = L + (41 if upper else 0)
    num = (4 if second else 3)*n*log2
    a = total = Q
    for j in range(1,n):
        a = rounded(a*num,2*j*Q,upper)
        total += a
    b = (R+int(upper))*(3 if second else 1)
    c = Q*(4 if second else 1)
    return rounded(total*b**n,c**n,upper)

def moments(upper):
    f,g = [Q],[0]
    for n in range(1,162):
        a = Q - gamma_tail(n,False,not upper) + gamma_tail(n,True,upper)
        assert a>0
        g.append(a)
        f.append(rounded(sum(f[n-i]*g[i] for i in range(1,n+1)),n*Q,upper))
    return f

if __name__ == '__main__':
    lo,hi = moments(False),moments(True)
    assert all(0 < a <= b for a,b in zip(lo,hi))
    diff_lo = [lo[i]-hi[i+1] for i in range(161)]
    diff_hi = [hi[i]-lo[i+1] for i in range(161)]
    assert all(diff_lo[i]>diff_hi[i+1] for i in range(76,160))
    for n,limit in [(76,133959),(84,117022)]:
        assert diff_hi[n]*10**8 < limit*Q
        print(n, diff_lo[n]/Q, diff_hi[n]/Q)
    assert diff_lo[76]*10**8>133958*Q
